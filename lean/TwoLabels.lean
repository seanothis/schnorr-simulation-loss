import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Project B. A finite, fixed-key semantics for moving from exact-pair
freshness to fresh messages with two disjoint message labels.

The hash address is A = M × C. The first table contains answers to queries
made before any signature at an address. The second table contains the
challenges used by the signer. Each miss samples uniformly from D.
-/

namespace TwoLabels

variable {M C K D R A : Type}

/-- Finite adaptive interaction. Private random coins may be fixed first. -/
inductive Tree (M C D R : Type) : Type
  | done (a : M × C) (r : R)
  | ask (a : M × C) (next : D → Tree M C D R)
  | sign (m : M) (next : C → R → Tree M C D R)

/-- Budgets hold on every branch, including unused query allowances. -/
inductive Within : Tree M C D R → ℕ → ℕ → Prop
  | done {a r s h} : Within (.done a r) s h
  | ask {a next s h} : (∀ e, Within (next e) s h) → Within (.ask a next) s (h+1)
  | sign {m next s h} : (∀ c r, Within (next c r) s h) → Within (.sign m next) (s+1) h

/-- K indexes the equally likely *distinct* commitments at the fixed key. -/
structure Protocol (K C D R : Type) where
  com : K → C
  reply : K → D → R
  accept : C → D → R → Bool
  inj : Function.Injective com
  correct : ∀ k e, accept (com k) e (reply k e) = true
  unique : ∀ c e r r', accept c e r = true → accept c e r' = true → r = r'

def avg {I : Type} [Fintype I] (f : I → ℚ) : ℚ := (∑ i, f i) / Fintype.card I

lemma avg_const {I : Type} [Fintype I] [Nonempty I] (x : ℚ) :
    avg (fun _ : I => x) = x := by
  have hn : (Fintype.card I : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, nsmul_eq_mul, hn]

lemma avg_mono {I : Type} [Fintype I] {f g : I → ℚ} (h : ∀ i, f i ≤ g i) :
    avg f ≤ avg g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

lemma avg_add {I : Type} [Fintype I] (f g : I → ℚ) :
    avg (fun i => f i + g i) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

variable [Fintype D] [Nonempty D]

def draw (u : Option D) (f : D → ℚ) : ℚ :=
  match u with
  | some e => f e
  | none => avg f

lemma draw_const (u : Option D) (x : ℚ) : draw u (fun _ => x) = x := by
  cases u <;> simp [draw, avg_const]

omit [Nonempty D] in
lemma draw_mono (u : Option D) {f g : D → ℚ} (h : ∀ i, f i ≤ g i) :
    draw u f ≤ draw u g := by
  cases u with
  | some e => exact h e
  | none => exact avg_mono h

lemma draw_add (u : Option D) (f : D → ℚ) (x : ℚ) :
    draw u (fun i => f i + x) = draw u f + x := by
  cases u with
  | some e => rfl
  | none => simp only [draw, avg_add, avg_const]

variable [DecidableEq M] [DecidableEq C] [DecidableEq R]
abbrev Addr (M C : Type) := M × C
abbrev Table (M C D : Type) := Addr M C → Option D
abbrev Returned (M C R : Type) := List (Addr M C × R)

/-- H records external hash queries at unsigned addresses. S records signing
challenges. L is the exact returned-pair log. -/
structure State (M C D R : Type) where
  H : Table M C D
  S : Table M C D
  L : Returned M C R

def empty : State M C D R := ⟨fun _ => none, fun _ => none, []⟩

def visible (t : State M C D R) (a : Addr M C) := (t.S a).or (t.H a)

def recordHash (t : State M C D R) (a : Addr M C) (e : D) : State M C D R :=
  if (t.S a).isSome then t else {t with H := Function.update t.H a (some e)}

def recordSign (t : State M C D R) (a : Addr M C) (e : D) (r : R) : State M C D R :=
  {t with S := Function.update t.S a (some e), L := (a, r) :: t.L}

variable (P : Protocol K C D R) [Fintype K] [Nonempty K]

/-- false = original SUF game. true = EUF game with all signatures under
(true,m), hash queries under (signed?,m), and final output under (false,m).
The target verifier is always on an unsigned message, so only checks validity.
Neither table is supplied to the interacting tree. -/
def run (tagged : Bool) : Tree M C D R → State M C D R → ℚ
  | .done a r, t =>
    draw (if tagged then t.H a else visible t a) fun e =>
      if P.accept a.2 e r = true ∧ (tagged = true ∨ (a,r) ∉ t.L) then 1 else 0
  | .ask a next, t =>
    draw (visible t a) fun e => run tagged (next e) (recordHash t a e)
  | .sign m next, t =>
    avg fun k : K =>
      let a := (m,P.com k)
      draw (if tagged then t.S a else visible t a) fun e =>
        run tagged (next (P.com k) (P.reply k e)) (recordSign t a e (P.reply k e))

lemma draw_bounds (u : Option D) (f : D → ℚ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ draw u f ∧ draw u f ≤ 1 := by
  constructor
  · exact (draw_const u 0).symm.le.trans (draw_mono u fun i => (hf i).1)
  · exact (draw_mono u fun i => (hf i).2).trans (draw_const u 1).le

lemma run_bounds (b : Bool) (x : Tree M C D R) (t : State M C D R) :
    0 ≤ run P b x t ∧ run P b x t ≤ 1 := by
  induction x generalizing t with
  | done a r =>
    rw [run]
    apply draw_bounds
    intro e
    split <;> norm_num
  | ask a next ih =>
    rw [run]
    exact draw_bounds _ _ (fun e => ih e _)
  | sign m next ih =>
    rw [run]
    change 0 ≤ draw (none : Option K) _ ∧ draw (none : Option K) _ ≤ 1
    exact draw_bounds _ _ (fun k => draw_bounds _ _ (fun e => ih _ _ _))

/-- The signer challenge at every recorded address has a corresponding
valid reply in the returned-pair log. -/
def Sound (t : State M C D R) : Prop :=
  ∀ a e, t.S a = some e → ∃ r, (a,r) ∈ t.L ∧ P.accept a.2 e r = true

omit [Fintype D] [Nonempty D] [DecidableEq R] [Fintype K] [Nonempty K] in
lemma sound_hash {t : State M C D R} (ht : Sound P t) (a : Addr M C) (e : D) :
    Sound P (recordHash t a e) := by
  unfold recordHash
  split <;> exact ht

omit [Fintype D] [Nonempty D] [DecidableEq R] [Fintype K] [Nonempty K] in
lemma sound_sign {t : State M C D R} (ht : Sound P t) (m : M) (k : K) (e : D) :
    Sound P (recordSign t (m,P.com k) e (P.reply k e)) := by
  intro a d hs
  by_cases he : a = (m,P.com k)
  · subst a
    simp [recordSign] at hs
    subst d
    exact ⟨_, List.mem_cons_self, P.correct k e⟩
  · simp [recordSign, he] at hs
    obtain ⟨r, hr, hv⟩ := ht a d hs
    exact ⟨_, List.mem_cons_of_mem _ hr, hv⟩

lemma terminal {t : State M C D R} (ht : Sound P t) (a : Addr M C) (r : R) :
    run P false (.done a r) t ≤ run P true (.done a r) t := by
  cases hs : t.S a with
  | none =>
    simp only [run, Bool.false_eq_true, ite_false, ite_true, visible, hs, Option.none_or]
    apply draw_mono
    intro e
    split_ifs <;> norm_num
    tauto
  | some e =>
    obtain ⟨r', hmem, hv⟩ := ht a e hs
    have hz : run P false (.done a r) t = 0 := by
      simp only [run, Bool.false_eq_true, ite_false, visible, hs, Option.some_or, draw]
      apply ite_eq_right
      rintro ⟨hr, h⟩
      have : r = r' := P.unique _ _ _ _ hr hv
      exact h.resolve_left (by decide) (this.symm ▸ hmem)
    exact hz.le.trans (run_bounds P true _ _).1

/-- Only one commitment for each index. Bound the covered set separately
for each message, so distinct messages need no union bound. -/
def covered (t : State M C D R) (m : M) : Finset K :=
  Finset.univ.filter fun k => (t.H (m,P.com k)).isSome

omit [Fintype D] [Nonempty D] [DecidableEq R] [Nonempty K] in
lemma covered_hash (t : State M C D R) (a : Addr M C) (e : D) (m : M) :
    (covered P (recordHash t a e) m).card ≤ (covered P t m).card + 1 := by
  let hit := Finset.univ.filter fun k : K => (m,P.com k) = a
  have hh : hit.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro k hk j hj
    exact P.inj (congrArg Prod.snd
      ((Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hj).2.symm))
  classical
  have hs : covered P (recordHash t a e) m ⊆ covered P t m ∪ hit := by
    intro k hk
    by_cases he : (m,P.com k) = a
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
    · apply Finset.mem_union.mpr
      left
      unfold recordHash at hk
      split at hk
      · exact hk
      · simpa [covered, he] using hk
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hh _))

section Arithmetic

lemma size_pos (I : Type) [Fintype I] [Nonempty I] : (0 : ℚ) < Fintype.card I := by
  exact_mod_cast Fintype.card_pos

lemma size_ge (I : Type) [Fintype I] [Nonempty I] : (1 : ℚ) ≤ Fintype.card I := by
  exact_mod_cast Fintype.card_pos

/-- At a prequeried address the fresh challenge can still agree with
the known one. Pay the additional cost only on disagreement. -/
lemma diagonal (f g : D → ℚ) (e : D) (b : ℚ)
    (hf : f e ≤ 1) (hg : ∀ i, 0 ≤ g i) (h : f e ≤ g e + b) :
    f e ≤ avg g + (b + (1 - b) * (1 - 1 / Fintype.card D : ℚ)) := by
  have ht : g e ≤ ∑ i, g i :=
    Finset.single_le_sum (f := g) (fun i _ => hg i) (Finset.mem_univ e)
  have hd := size_pos D
  have hc := mul_nonneg (sub_nonneg.mpr (size_ge D)) (sub_nonneg.mpr hf)
  unfold avg
  field_simp
  nlinarith

lemma avg_extra [DecidableEq K] (S : Finset K) (b x : ℚ) :
    avg (fun k : K => b + if k ∈ S then x else 0) =
      b + (S.card : ℚ) / Fintype.card K * x := by
  rw [avg_add, avg_const]
  unfold avg
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  ring

def loss (K D : Type) [Fintype K] [Fintype D] (q s : ℕ) : ℚ :=
  1 - (1 - (q : ℚ) / Fintype.card K * (1 - 1 / Fintype.card D)) ^ s

lemma loss_le (K D : Type) [Fintype K] [Nonempty K] [Fintype D] [Nonempty D]
    {q : ℕ} (h : q ≤ Fintype.card K) (s : ℕ) : loss K D q s ≤ 1 := by
  have h₁ : (q : ℚ) / Fintype.card K ≤ 1 := (div_le_one (size_pos K)).mpr (by exact_mod_cast h)
  have h₃ : (0 : ℚ) ≤ 1 - 1 / Fintype.card D :=
    sub_nonneg.mpr ((div_le_one (size_pos D)).mpr (size_ge D))
  exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_right h₁ h₃).trans (by simp))) s)

lemma recurrence (K D : Type) [Fintype K] [Fintype D] (q s : ℕ) :
    loss K D q (s + 1) =
    loss K D q s + (q : ℚ) / Fintype.card K *
      ((1 - loss K D q s) * (1 - 1 / Fintype.card D)) := by
  unfold loss
  rw [pow_succ]
  ring

lemma loss_nonneg (K D : Type) [Fintype K] [Nonempty K] [Fintype D] [Nonempty D]
    {q : ℕ} (h : q ≤ Fintype.card K) (s : ℕ) : 0 ≤ loss K D q s := by
  induction s with
  | zero => simp [loss]
  | succ s ih =>
    rw [recurrence]
    exact add_nonneg ih (mul_nonneg (by positivity) (mul_nonneg
      (sub_nonneg.mpr (loss_le K D h s))
      (sub_nonneg.mpr ((div_le_one (size_pos D)).mpr (size_ge D)))))

end Arithmetic
end TwoLabels
