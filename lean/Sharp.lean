import CheckStrong
import ComposeWin

/-!
Project B · Sharpness of the terminal loss and weighted comparisons
Private research, 13 December 2026. Project A's unchanged terminal-loss
theorems enter through ComposeWin. The lower bound is an existence
argument in a model of pure functions with no complexity condition.

Main theorems under ProjectB.Sharp
* sharp_all, sharp_loss and tight_memo
* exact_support and weighted_reduction
* single_hash, constraints12, sharp12 and corner_hit
-/

/-! ## Core -/
section
/-! States after querying a finite set of marked addresses at one message.
This is a proof about the typed query model with arbitrary pure functions. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.Sharp
open CacheReview
noncomputable section
variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

def freeAt (t : View M X n) (a : M × X × X) : Prop :=
  t.S a = none ∧ ∀ r, (a,r) ∉ t.L

structure Ready (m z : M) (U : Finset (EvenNonce C)) (v : EvenNonce C → ZMod n)
    (t : View M X n) : Prop where
  marked : ∀ k ∈ U, freeAt t (m,(model C d id).com k) ∧ t.H (m,(model C d id).com k) = some (v k)
  other : ∀ k ∉ U, visible t (m,(model C d id).com k) = t.S (m,(model C d id).com k)
  spare : m ≠ z → ∀ k, freeAt t (z,(model C d id).com k) ∧ t.H (z,(model C d id).com k) = none

def gap (x : Prog M X n (Output M X n)) (t : View M X n) (l : List (M × X × X)) (w : ℝ) :=
  win (leftGame C d x t) - w * win (rightGame C d x t l)

end
end ProjectB.Sharp
end

/-! ## Selectors -/
section
/-! Public indexing of fixed-key trees, for an information-theoretic extremum.
The witness below is a noncomputable family selected from the range of the
given programs. Neither time bounds nor an algorithm for finding a secret
are part of this existence argument. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp
namespace ProjectB.Sharp
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X)

omit [DecidableEq X] in
theorem nonce_pair (hK : 2 ≤ Fintype.card (EvenNonce C)) :
    ∃ k₀ k₁ : EvenNonce C, k₀ ≠ k₁ :=
  Fintype.one_lt_card_iff.mp hK

theorem wrong_map (hK : 2 ≤ Fintype.card (EvenNonce C)) :
    ∃ bad : X → X, ∀ y, bad y ≠ y := by
  obtain ⟨i,j,hij⟩ := nonce_pair C hK
  let a := C.x (C.mulG i.1)
  let b := C.x (C.mulG j.1)
  have hab : a ≠ b := fun he =>
    hij (Subtype.ext (C.mulG_injective (C.eq_of_x_eq i.2.1 j.2.1 he
      (i.2.2.trans j.2.2.symm))))
  refine ⟨fun y => if y = a then b else a, ?_⟩
  intro y
  by_cases hy : y = a
  · subst y
    simpa using hab.symm
  · simpa [hy] using Ne.symm hy

variable (f : EvenNonce C → Prog M X n (Output M X n))

omit [DecidableEq E] [DecidableEq X] in
private theorem choose_tree (pk : Stmt C) :
    ∃ t ∈ Set.range f, ∀ d, publicKey C d = pk → t = f d := by
  by_cases hp : ∃ d, publicKey C d = pk
  · obtain ⟨i,hi⟩ := hp
    refine ⟨f i, ⟨i,rfl⟩, ?_⟩
    intro j hj
    have hc : C.mulG i.val = C.mulG j.val := congrArg Subtype.val (hi.trans hj.symm)
    exact congrArg f (Subtype.ext (C.mulG_injective hc))
  · obtain ⟨i⟩ := (inferInstance : Nonempty (EvenNonce C))
    exact ⟨f i, ⟨i,rfl⟩, fun j hj => False.elim (hp ⟨j,hj⟩)⟩

/-- Single admissible caller. Every public statement, even off the support
of the key law, receives a tree from the specified family. -/
def promote : SignatureAlg.StrongUnforgeableAdversary (scheme C M) where
  main pk := Classical.choose (choose_tree C f pk)

theorem promote_key (d : EvenNonce C) :
    (promote C f).main (publicKey C d) = f d :=
  (Classical.choose_spec (choose_tree C f (publicKey C d))).2 d rfl

theorem promote_budget (s h : ℕ) (hf : ∀ d, FiatShamir.signHashQueryBound M (f d) s h) :
    ∀ pk, FiatShamir.signHashQueryBound M ((promote C f).main pk) s h := by
  intro pk
  obtain ⟨d,hd⟩ := (Classical.choose_spec (choose_tree C f pk)).1
  change f d = (promote C f).main pk at hd
  rw [← hd]
  exact hf d

#print axioms nonce_pair
#print axioms wrong_map
#print axioms promote_key
#print axioms promote_budget
end
end ProjectB.Sharp
end

/-! ## EndPair -/
section
/-! Exact terminal scores for an unsigned address with known challenge
and for an unseen challenge. These statements use the actual verifiers. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.Sharp
open CacheReview RepeatCost
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)
    (m : M)

theorem left_known (k : EvenNonce C) (e : ZMod n) (t : View M X n)
    (hs : t.S (m,(model C d id).com k) = none)
    (hh : t.H (m,(model C d id).com k) = some e)
    (hf : ∀ r, ((m,(model C d id).com k),r) ∉ t.L) :
    win (leftGame C d (pure (m,(model C d id).com k,(model C d id).reply k e)) t) = 1 := by
  let q := (model C d id).com k
  let s := (model C d id).reply k e
  have hl : SignatureAlg.signingLogContains (logView t.L).reverse m (q,s) = false := by
    exact Bool.eq_false_iff.mpr (fun h => hf s ((log_exact_rev t.L (m,q) s).mp h))
  change win (leftGame C d (pure (m,q,s)) t) = 1
  simp only [leftGame, withLog_pure, sourceEnd, exec_map, hl, Bool.not_false, Bool.true_and]
  unfold execROM
  rw [verify_rom C d, verify_source]
  simp only [q, s, visible, hs, Option.none_or, hh, answer, map_pure,
    (model C d id).correct, win_pure, ite_true]

theorem right_known (k : EvenNonce C) (e : ZMod n) (t : View M X n) (l : Addresses M X)
    (hh : t.H (m,(model C d id).com k) = some e) :
    win (rightGame C d (pure (m,(model C d id).com k,(model C d id).reply k e)) t l) = 1 := by
  let q := (model C d id).com k
  change win (rightGame C d (pure (m,q,(model C d id).reply k e)) t l) = 1
  simp only [rightGame, routed_pure, withLog_pure, targetEnd, exec_map,
    fresh_rev, Bool.not_false, Bool.true_and]
  unfold execROM
  rw [verify_rom C d, show ((false,m),q) = label false (m,q) from rfl, verify_labelled]
  simp only [q, hh, answer, map_pure, (model C d id).correct, win_pure, ite_true]

theorem right_bad (k : EvenNonce C) (e : ZMod n) (t : View M X n) (l : Addresses M X)
    (hh : t.H (m,(model C d id).com k) = some e) :
    win (rightGame C d (pure (m,(model C d id).com k,(model C d id).reply k e + 1)) t l) = 0 := by
  let q := (model C d id).com k
  let r := (model C d id).reply k e
  have ha : (model C d id).accept q e (r + 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hr : r + 1 = r := (model C d id).unique _ _ _ _ h ((model C d id).correct k e)
    exact one_ne_zero (add_left_cancel (a := r) (hr.trans (add_zero r).symm))
  change win (rightGame C d (pure (m,q,r + 1)) t l) = 0
  simp only [rightGame, routed_pure, withLog_pure, targetEnd, exec_map,
    fresh_rev, Bool.not_false, Bool.true_and]
  unfold execROM
  rw [verify_rom C d, show ((false,m),q) = label false (m,q) from rfl, verify_labelled]
  change t.H (m,q) = some e at hh
  simp only [hh, answer, map_pure, ha, win_pure, Bool.false_eq_true, ite_false]

private theorem fresh_score (k : EvenNonce C) (e : ZMod n) :
    win (((model C d id).accept ((model C d id).com k) ·
      ((model C d id).reply k e)) <$> answer none) = (1:ℝ) / n := by
  let P := model C d id
  have ha (z : ZMod n) : P.accept (P.com k) z (P.reply k e) = true ↔ z = e := by
    constructor
    · intro hz
      exact reply_inj C d k (P.unique _ _ _ _ (P.correct k z) hz)
    · rintro rfl
      exact P.correct k _
  change win ((P.accept (P.com k) · (P.reply k e)) <$> answer none) = _
  rw [← bind_pure_comp, win_answer]
  simp [pick, win_pure, mean, ha, ZMod.card]

theorem left_fresh (k : EvenNonce C) (e : ZMod n) (t : View M X n)
    (hs : t.S (m,(model C d id).com k) = none)
    (hh : t.H (m,(model C d id).com k) = none)
    (hf : ∀ r, ((m,(model C d id).com k),r) ∉ t.L) :
    win (leftGame C d (pure (m,(model C d id).com k,(model C d id).reply k e)) t) = (1:ℝ) / n := by
  let q := (model C d id).com k
  let s := (model C d id).reply k e
  have hl : SignatureAlg.signingLogContains (logView t.L).reverse m (q,s) = false := by
    exact Bool.eq_false_iff.mpr (fun h => hf s ((log_exact_rev t.L (m,q) s).mp h))
  change win (leftGame C d (pure (m,q,s)) t) = _
  simp only [leftGame, withLog_pure, sourceEnd, exec_map, hl, Bool.not_false, Bool.true_and]
  unfold execROM
  rw [verify_rom C d, verify_source, Functor.map_map]
  simp only [q, visible, hs, Option.none_or, hh]
  exact fresh_score C d k e

theorem right_fresh (k : EvenNonce C) (e : ZMod n) (t : View M X n) (l : Addresses M X)
    (hh : t.H (m,(model C d id).com k) = none) :
    win (rightGame C d (pure (m,(model C d id).com k,(model C d id).reply k e)) t l) =
      (1:ℝ) / n := by
  let q := (model C d id).com k
  change win (rightGame C d (pure (m,q,(model C d id).reply k e)) t l) = _
  simp only [rightGame, routed_pure, withLog_pure, targetEnd, exec_map,
    fresh_rev, Bool.not_false, Bool.true_and]
  unfold execROM
  rw [verify_rom C d, show ((false,m),q) = label false (m,q) from rfl, verify_labelled,
    hh, Functor.map_map]
  exact fresh_score C d k e

#print axioms left_known
#print axioms right_known
#print axioms right_bad
#print axioms left_fresh
#print axioms right_fresh
end
end ProjectB.Sharp
end

/-! ## Reject -/
section
/-! Exact zero terminal payoff on both sides for an incorrect key coordinate. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.Sharp
open CacheReview RepeatCost
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)
    (m : M)

private lemma pick_zero (v : Option (ZMod n)) : pick v (fun _ => 0) = 0 := by
  cases v <;> simp [pick, mean_const]

theorem left_wrong (c : X × X) (r : ZMod n) (t : View M X n)
    (hp : c.2 ≠ C.x (C.mulG d.1)) :
    win (leftGame C d (pure (m,c,r)) t) = 0 := by
  have ha (z : ZMod n) : (model C d id).accept c z r = false :=
    sigma_verify_wrong_key C (P := publicKey C d) (r := c.1) hp z r
  simp only [leftGame, withLog_pure, sourceEnd, exec_map]
  unfold execROM
  rw [verify_rom C d, verify_source, Functor.map_map, ← bind_pure_comp, win_answer]
  simp only [ha, Bool.and_false, win_pure, Bool.false_eq_true, ite_false, pick_zero]

theorem right_wrong (c : X × X) (r : ZMod n) (t : View M X n) (l : Addresses M X)
    (hp : c.2 ≠ C.x (C.mulG d.1)) :
    win (rightGame C d (pure (m,c,r)) t l) = 0 := by
  have ha (z : ZMod n) : (model C d id).accept c z r = false :=
    sigma_verify_wrong_key C (P := publicKey C d) (r := c.1) hp z r
  simp only [rightGame, routed_pure, withLog_pure, targetEnd, exec_map,
    fresh_rev, Bool.not_false, Bool.true_and]
  unfold execROM
  rw [verify_rom C d, show ((false,m),c) = label false (m,c) from rfl, verify_labelled,
    Functor.map_map, ← bind_pure_comp, win_answer]
  simp only [ha, win_pure, Bool.false_eq_true, ite_false, pick_zero]

#print axioms left_wrong
#print axioms right_wrong
end
end ProjectB.Sharp
end

/-! ## Average -/
section
/-! Exact integration for a single continuation shared by the two games. -/
namespace ProjectB.Sharp
noncomputable section

section
variable {I : Type} [Fintype I] [Nonempty I]

omit [Nonempty I] in
theorem lin_mean (f g : I → ℝ) (w : ℝ) :
    mean f - w * mean g = mean (fun i => f i - w * g i) := by
  simp only [mean, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_div_assoc, sub_div]

theorem lin_pick (v : Option I) (f g : I → ℝ) (w b : ℝ)
    (h : ∀ i, f i - w * g i = b) : pick v f - w * pick v g = b := by
  cases v with
  | none => rw [pick, pick, lin_mean, funext h, mean_const]
  | some i => exact h i

omit [Nonempty I] in
theorem single_mean (g : I → ℝ) (i : I) (h : ∀ j, j ≠ i → g j = 0) :
    mean g = g i / Fintype.card I := by
  unfold mean
  rw [Finset.sum_eq_single i (fun j _ hj => h j hj) (by simp)]

theorem mean_cases [DecidableEq I] (U : Finset I) (f : I → ℝ) (b c : ℝ)
    (ho : ∀ k ∉ U, f k = b) (hi : ∀ k ∈ U, f k = c) :
    mean f = b + (U.card : ℝ) / Fintype.card I * (c - b) := by
  have he : f = fun i => b + if i ∈ U then c - b else 0 := by
    funext i
    by_cases h : i ∈ U
    · rw [hi i h, ite_eq_left h]; ring
    · rw [ho i h, ite_eq_right h, add_zero]
  rw [he, mean_add, mean_const]
  unfold mean
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  ring
end
#print axioms mean_cases
end
end ProjectB.Sharp
end

/-! ## Updates -/
section
/-! Removing exactly the signed index from the marked set. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.Sharp
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

omit [Fact n.Prime] in
private theorem preserve_free {a b : M × X × X} {t : View M X n} (e r : ZMod n)
    (hne : a ≠ b) (ha : freeAt t a) : freeAt (recordSign t b e r) a := by
  constructor
  · simp only [recordSign, Function.update_of_ne hne]
    exact ha.1
  · intro s hs
    rcases List.mem_cons.mp hs with hh|hh
    · exact hne (congrArg Prod.fst hh)
    · exact ha.2 s hh

theorem ready_hit (m z : M) (U : Finset (EvenNonce C)) (v : EvenNonce C → ZMod n)
    (t : View M X n) (ht : Ready C d m z U v t) (k : EvenNonce C) (e : ZMod n) :
    Ready C d m z (U.erase k) v
      (recordSign t (m,(model C d id).com k) e ((model C d id).reply k e)) := by
  have ne (j : EvenNonce C) (hj : j ≠ k) :
      (m,(model C d id).com j) ≠ (m,(model C d id).com k) :=
    fun h => hj ((model C d id).inj (congrArg Prod.snd h))
  constructor
  · intro j hj
    obtain ⟨hd,hu⟩ := Finset.mem_erase.mp hj
    obtain ⟨hf,hh⟩ := ht.marked j hu
    exact ⟨preserve_free _ _ (ne j hd) hf,hh⟩
  · intro j hj
    by_cases hd : j = k
    · subst j
      simp [recordSign,visible]
    · have hnot : j ∉ U := fun h => hj (Finset.mem_erase.mpr ⟨hd,h⟩)
      simp only [recordSign, visible, Function.update_of_ne (ne j hd)]
      exact ht.other j hnot
  · intro hm j
    have hn : (z,(model C d id).com j) ≠ (m,(model C d id).com k) :=
      fun h => hm (congrArg Prod.fst h.symm)
    obtain ⟨hf,hh⟩ := ht.spare hm j
    exact ⟨preserve_free _ _ hn hf,hh⟩

#print axioms ready_hit
end
end ProjectB.Sharp
end

/-! ## Prefix -/
section
/-! Query a finite set of marked addresses before starting a common continuation.
The hash answers determine the choice of continuation. Both experiments use
the same reply at each prefix step and no signature is requested there. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.Sharp
open CacheReview
noncomputable section

private lemma pick_gap {I : Type} [Fintype I] [Nonempty I]
    (o : Option I) (f g : I → ℝ) (w b : ℝ) (h : ∀ i, f i - w * g i = b) :
    pick o f - w * pick o g = b := by
  cases o with
  | some i => exact h i
  | none =>
    have he : mean (fun i => f i - w * g i) = b := by
      rw [funext h, mean_const]
    simpa only [pick, mean, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc]
      using he

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

private lemma register (m z : M) (U : Finset (EvenNonce C)) (v : EvenNonce C → ZMod n)
    (t : View M X n) (ht : ∀ a, freeAt t a) (hr : Ready C d m z U v t)
    (k : EvenNonce C) (e : ZMod n) :
    let t' := recordHash t (m,(model C d id).com k) e
    (∀ a, freeAt t' a) ∧ Ready C d m z (insert k U) (Function.update v k e) t' := by
  let a := fun j => (m,(model C d id).com j)
  have han (j) (h : j ≠ k) : a j ≠ a k := fun he =>
    h ((model C d id).inj (congrArg Prod.snd he))
  have hs : t.S (a k) = none := (ht _).1
  let t' : View M X n := recordHash t (a k) e
  have he : t'.H = Function.update t.H (a k) (some e) := by
    simp [t', recordHash, hs]
  have hb : ∀ q, freeAt t' q := by
    intro q
    unfold t' recordHash
    split <;> exact ht q
  refine ⟨hb, ⟨?_, ?_, ?_⟩⟩
  · intro j hj
    refine ⟨hb _, ?_⟩
    change t'.H (a j) = some (Function.update v k e j)
    by_cases h : j = k
    · simp [he, h]
    · rw [he, Function.update_of_ne (han j h), Function.update_of_ne h]
      exact (hr.marked j ((Finset.mem_insert.mp hj).resolve_left h)).2
  · intro j hj
    have h : j ≠ k := fun h => hj (Finset.mem_insert.mpr (.inl h))
    have hj' : j ∉ U := fun h' => hj (Finset.mem_insert.mpr (.inr h'))
    change visible t' (a j) = t'.S (a j)
    unfold visible
    rw [(hb _).1, he, Function.update_of_ne (han j h)]
    have hv : visible t (a j) = t.S (a j) := hr.other j hj'
    unfold visible at hv
    rw [(ht _).1] at hv
    exact hv
  · intro hm j
    refine ⟨hb _, ?_⟩
    have h : (z,(model C d id).com j) ≠ a k :=
      fun h' => hm (congrArg Prod.fst h'.symm)
    change t'.H _ = none
    rw [he, Function.update_of_ne h]
    exact (hr.spare hm j).2

private lemma collect (m z : M) (U : Finset (EvenNonce C)) (s r : ℕ) (w b : ℝ)
    (h : ∀ v : EvenNonce C → ZMod n, ∃ x : Prog M X n (Output M X n),
      FiatShamir.signHashQueryBound M x s r ∧
      ∀ t, (∀ a, freeAt t a) → Ready C d m z U v t → gap C d x t [] w = b) :
    ∃ x : Prog M X n (Output M X n),
      FiatShamir.signHashQueryBound M x s (U.card + r) ∧ gap C d x empty [] w = b := by
  induction U using Finset.induction_on generalizing r with
  | empty =>
    obtain ⟨x,hq,hx⟩ := h (fun _ => 0)
    refine ⟨x, by simpa using hq, hx empty (by simp [freeAt, empty]) ?_⟩
    constructor <;> simp [freeAt, empty, visible]
  | @insert k U hk ih =>
    rw [Finset.card_insert_of_notMem hk, Nat.add_right_comm U.card 1 r, Nat.add_assoc]
    apply ih
    intro v
    let a := (m,(model C d id).com k)
    choose f hq hx using (fun e => h (Function.update v k e))
    refine ⟨liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query (.inl (.inr a))) >>= f, ?_, ?_⟩
    · simp only [FiatShamir.signHashQueryBound, isQueryBoundP_query_bind_iff]
      exact ⟨⟨by simp, fun e => (hq e).1⟩, ⟨by simp, fun e => by simpa using (hq e).2⟩⟩
    · intro t ht hr
      have hl : Tracks t [] := by
        intro q
        simp [(ht q).1]
      unfold gap
      rw [left_hash, right_hash C d a f t [] hl]
      apply pick_gap
      intro e
      obtain ⟨hb,hu⟩ := register C d m z U v t ht hr k e
      exact hx e _ hb hu

theorem «prefix» (m z : M) (U : Finset (EvenNonce C)) (s : ℕ) (w b : ℝ)
    (h : ∀ v : EvenNonce C → ZMod n, ∃ x : Prog M X n (Output M X n),
      FiatShamir.signHashQueryBound M x s 0 ∧
      ∀ t l, Ready C d m z U v t → gap C d x t l w = b) :
    ∃ x : Prog M X n (Output M X n),
      FiatShamir.signHashQueryBound M x s U.card ∧ gap C d x empty [] w = b := by
  refine collect C d m z U s 0 w b ?_
  intro v
  obtain ⟨x,hq,hx⟩ := h v
  exact ⟨x,hq,fun t _ => hx t []⟩

#print axioms ProjectB.Sharp.prefix
end
end ProjectB.Sharp
end

/-! ## Price -/
section
/-! A support function for arbitrary nonnegative weight on the labelled score.
Stopping with a deliberate rejection is allowed. -/
namespace ProjectB.Sharp
noncomputable section

def value (k n : ℕ) : ℕ → ℕ → ℝ → ℝ
  | 0, u, w => max (1-w) 0 * (if u = 0 then (1:ℝ) / n else 1)
  | s+1, u, w =>
    let b := value k n s u w
    let c := value k n s (u-1) (w/n)
    b + (u:ℝ) / k * (max b c - b)

lemma value_step (k n s u : ℕ) (w : ℝ) : value k n s u w ≤ value k n (s+1) u w := by
  rw [value]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr (le_max_left _ _)))

lemma value_stop (k n s u : ℕ) (w : ℝ) :
    max (1-w) 0 * (if u = 0 then (1:ℝ) / n else 1) ≤ value k n s u w := by
  induction s with
  | zero => rw [value]
  | succ s ih => exact ih.trans (value_step k n s u w)

lemma value_empty (k n s : ℕ) (w : ℝ) :
    value k n s 0 w = max (1-w) 0 * (1/n) := by
  induction s with
  | zero => simp [value]
  | succ s ih => simp [value, ih]

lemma value_reserved (k n s : ℕ) (hn : 2 ≤ n) (w : ℝ) (hw : 0 ≤ w)
    (ht : w ≤ 1 / (n:ℝ)) :
    value k n s 0 (w/n) ≤ value k n s 1 w := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hh : (1:ℝ)/n ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [value_empty]
  apply le_trans _ (value_stop k n s 1 w)
  rw [ite_eq_right (by decide : (1:ℕ) ≠ 0), mul_one]
  have h := mul_le_mul_of_nonneg_right (show max (1-w/n) 0 ≤ 1 from
    max_le (sub_le_self _ (by positivity)) zero_le_one) (show (0:ℝ) ≤ 1/n by positivity)
  exact (h.trans (by linarith : 1 * (1/(n:ℝ)) ≤ 1-w)).trans (le_max_left _ _)

#print axioms value_reserved
end
end ProjectB.Sharp
end

/-! ## Stop -/
section
/-! A single terminal program realises the zero-signature value simultaneously
for every compatible state. It uses no further public queries. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.Sharp
open CacheReview
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

theorem stop (m z : M) (U : Finset (EvenNonce C)) (v : EvenNonce C → ZMod n) (w : ℝ)
    (hw : w ≤ 1 ∨ 2 ≤ Fintype.card (EvenNonce C)) (ha : m ≠ z ∨ 0 < U.card) :
    ∃ x : Prog M X n (Output M X n), FiatShamir.signHashQueryBound M x 0 0 ∧
      ∀ t l, Ready C d m z U v t →
        gap C d x t l w = value (Fintype.card (EvenNonce C)) n 0 U.card w := by
  have hb (out : Output M X n) :
      FiatShamir.signHashQueryBound M (pure out : Prog M X n (Output M X n)) 0 0 := by
    simp [FiatShamir.signHashQueryBound]
  by_cases h : w ≤ 1
  · by_cases hu : 0 < U.card
    · obtain ⟨k,hk⟩ := Finset.card_pos.mp hu
      refine ⟨pure (m,(model C d id).com k,(model C d id).reply k (v k)), hb _, ?_⟩
      intro t l hr
      obtain ⟨⟨hs,hf⟩,hh⟩ := hr.marked k hk
      rw [gap, left_known C d m k (v k) t hs hh hf, right_known C d m k (v k) t l hh,
        value, ite_eq_right (Nat.ne_of_gt hu), max_eq_left (sub_nonneg.mpr h), mul_one, mul_one]
    · refine ⟨pure (z,(model C d id).com d,(model C d id).reply d 0), hb _, ?_⟩
      intro t l hr
      obtain ⟨⟨hs,hf⟩,hh⟩ := hr.spare (ha.resolve_right hu) d
      have hu' : U.card = 0 := Nat.eq_zero_of_not_pos hu
      rw [gap, left_fresh C d z d 0 t hs hh hf, right_fresh C d z d 0 t l hh, value,
        ite_eq_left hu', max_eq_left (sub_nonneg.mpr h), sub_mul, one_mul]
  · obtain ⟨bad,hb'⟩ := wrong_map C (hw.resolve_left h)
    let p := C.x (C.mulG d.1)
    refine ⟨pure (m,(p,bad p),0), hb _, ?_⟩
    intro t l _
    rw [gap, left_wrong C d m (p,bad p) 0 t (hb' p),
      right_wrong C d m (p,bad p) 0 t l (hb' p), value,
      max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), mul_zero, sub_zero, zero_mul]

#print axioms stop
end
end ProjectB.Sharp
end

/-! ## MakeStep -/
section
/-! The lower comparison. For each marked address there is a continuation
on the common response. All other responses at that address contribute zero
to the labelled score. The source always sees the common response there. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.Sharp
open CacheReview RepeatCost
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)
    (m z : M) (U : Finset (EvenNonce C)) (v : EvenNonce C → ZMod n)

def attains (s : ℕ) (w b : ℝ) : Prop :=
  ∃ x : Prog M X n (Output M X n), FiatShamir.signHashQueryBound M x s 0 ∧
    ∀ t l, Ready C d m z U v t → gap C d x t l w = b

theorem skip_step (s : ℕ) (w b : ℝ)
    (h : attains C d m z U v s w b) :
    attains C d m z U v (s+1) w b := by
  obtain ⟨x,hq,hx⟩ := h
  exact ⟨x, ⟨hq.1.mono (Nat.le_succ s), hq.2⟩, hx⟩

/-- All choices of continuations are made before the next signing query.
Even oracle answers off the support satisfy the structural budget. -/
theorem take_step (s : ℕ) (w b c : ℝ)
    (hb : attains C d m z U v s w b)
    (hc : ∀ k ∈ U, attains C d m z (U.erase k) v s (w/n) c) :
    attains C d m z U v (s+1) w (b + (U.card : ℝ) / Fintype.card (EvenNonce C) * (c-b)) := by
  classical
  let P := model C d id
  obtain ⟨x,hq,hx⟩ := hb
  have hex (k : EvenNonce C) :
      ∃ y : Prog M X n (Output M X n), FiatShamir.signHashQueryBound M y s 0 ∧
        (k ∈ U → ∀ t l, Ready C d m z (U.erase k) v t → gap C d y t l (w/n) = c) := by
    by_cases hk : k ∈ U
    · obtain ⟨y,hy,hr⟩ := hc k hk
      exact ⟨y,hy,fun _ => hr⟩
    · exact ⟨x,hq,fun h => False.elim (hk h)⟩
  choose Y qY hY using hex
  let idx := Function.invFun P.com
  have recover (k : EvenNonce C) : idx (P.com k) = k := Function.leftInverse_invFun P.inj k
  let f : (X × X) × ZMod n → Prog M X n (Output M X n) := fun r =>
    let k := idx r.1
    if k ∈ U then
      if r.2 = P.reply k (v k) then Y k
      else pure (m,P.com k,P.reply k (v k) + 1)
    else x
  have qf (r) : FiatShamir.signHashQueryBound M (f r) s 0 := by
    dsimp only [f]
    split
    · split
      · exact qY _
      · simp [FiatShamir.signHashQueryBound]
    · exact hq
  refine ⟨liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query (.inr m)) >>= f, ?_, ?_⟩
  · simp only [FiatShamir.signHashQueryBound, isQueryBoundP_query_bind_iff]
    exact ⟨⟨by simp, fun r => by simpa using (qf r).1⟩, ⟨by simp, fun r => (qf r).2⟩⟩
  intro t l ht
  let T (k : EvenNonce C) (e : ZMod n) :=
    recordSign t (m,P.com k) e (P.reply k e)
  let L (k : EvenNonce C) := (m,P.com k)::l
  let F (k : EvenNonce C) (e : ZMod n) :=
    win (leftGame C d (f (P.com k,P.reply k e)) (T k e))
  let G (k : EvenNonce C) (e : ZMod n) :=
    win (rightGame C d (f (P.com k,P.reply k e)) (T k e) (L k))
  unfold gap
  rw [left_sign, right_sign]
  change mean (fun k => pick (visible t (m,P.com k)) (F k)) -
    w * mean (fun k => pick (t.S (m,P.com k)) (G k)) = _
  rw [lin_mean]
  apply mean_cases
  · intro k hk
    rw [ht.other k hk]
    apply lin_pick
    intro e
    have hu : Ready C d m z U v (T k e) := by
      simpa only [Finset.erase_eq_of_notMem hk] using ready_hit C d m z U v t ht k e
    have eq : f (P.com k,P.reply k e) = x := by simp only [f, recover, ite_eq_right hk]
    dsimp only [F,G]
    rw [eq]
    exact hx _ _ hu
  · intro k hk
    obtain ⟨⟨hs,_⟩,hh⟩ := ht.marked k hk
    have miss (e : ZMod n) (he : e ≠ v k) : G k e = 0 := by
      have ne : P.reply k e ≠ P.reply k (v k) := fun h => he (reply_inj C d k h)
      have eq : f (P.com k,P.reply k e) =
          pure (m,P.com k,P.reply k (v k)+1) := by
        simp only [f, recover, ite_eq_left hk, ite_eq_right ne]
      dsimp only [G]
      rw [eq]
      exact right_bad C d m k (v k) _ _ hh
    have eq : f (P.com k,P.reply k (v k)) = Y k := by
      simp only [f, recover, ite_eq_left hk, ite_true]
    change t.S (m,P.com k) = none at hs
    change t.H (m,P.com k) = some (v k) at hh
    rw [visible, hs, hh, Option.none_or, pick, pick, single_mean (G k) (v k) miss, ZMod.card]
    rw [show w * (G k (v k) / n) = w / n * G k (v k) by ring]
    dsimp only [F,G]
    rw [eq]
    exact hY k hk _ _ (ready_hit C d m z U v t ht k (v k))

#print axioms skip_step
#print axioms take_step
end
end ProjectB.Sharp
end

/-! ## Reach -/
section
/-! Lower bound for every suffix of the game. A nontrivial message space
provides a spare unsigned address. For the additive comparison with two
or more hashes the strategy can instead reserve the last queried address. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.Sharp
open CacheReview
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)
    (m z : M) (U : Finset (EvenNonce C)) (v : EvenNonce C → ZMod n)

theorem reach (s : ℕ) (w : ℝ) (hw : 0 ≤ w)
    (hk : w ≤ 1 ∨ 2 ≤ Fintype.card (EvenNonce C))
    (ha : m ≠ z ∨ (w ≤ 1 ∧ 0 < U.card ∧ (U.card = 1 → w ≤ 1/(n:ℝ)))) :
    attains C d m z U v s w (value (Fintype.card (EvenNonce C)) n s U.card w) := by
  induction s generalizing U w with
  | zero =>
    exact stop C d m z U v w hk (ha.imp_right fun h => h.2.1)
  | succ s ih =>
    let K := Fintype.card (EvenNonce C)
    let b := value K n s U.card w
    let c := value K n s (U.card-1) (w/n)
    have hbase := ih U w hw hk ha
    rw [value]
    by_cases hc : c ≤ b
    · rw [max_eq_left hc, sub_self, mul_zero, add_zero]
      exact skip_step C d m z U v s w b hbase
    rw [max_eq_right (le_of_not_ge hc)]
    apply take_step C d m z U v s w b c hbase
    intro k hku
    have hn : 2 ≤ n := (Fact.out : n.Prime).two_le
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hdiv : w/n ≤ w := div_le_self hw hn1
    have her : (U.erase k).card = U.card - 1 := Finset.card_erase_of_mem hku
    have ha' : m ≠ z ∨ (w/n ≤ 1 ∧ 0 < (U.erase k).card ∧
        ((U.erase k).card = 1 → w/n ≤ 1/(n:ℝ))) := by
      rcases ha with h|⟨hw1,hu,hres⟩
      · exact Or.inl h
      · have hnot : U.card ≠ 1 := by
          intro h
          apply hc
          unfold b c
          rw [h]
          exact value_reserved K n s hn w hw (hres h)
        exact Or.inr ⟨hdiv.trans hw1,by omega,fun _ =>
          div_le_div_of_nonneg_right hw1 (by positivity)⟩
    have hnxt := ih (U.erase k) (w/n) (by positivity) (hk.imp_left (hdiv.trans ·)) ha'
    rw [her] at hnxt
    exact hnxt

theorem fixed_reach (s h : ℕ) (hh : h ≤ Fintype.card (EvenNonce C))
    (w : ℝ) (hw : 0 ≤ w)
    (hk : w ≤ 1 ∨ 2 ≤ Fintype.card (EvenNonce C))
    (ha : m ≠ z ∨ (w ≤ 1 ∧ 2 ≤ h)) :
    ∃ x : Prog M X n (Output M X n), FiatShamir.signHashQueryBound M x s h ∧
      gap C d x empty [] w = value (Fintype.card (EvenNonce C)) n s h w := by
  obtain ⟨T,_,ht⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (EvenNonce C))) (n := h) (by simpa using hh)
  subst h
  apply ProjectB.Sharp.prefix C d m z T s w _
  intro e
  apply reach C d m z T e s w hw hk
  exact ha.imp_right fun h => ⟨h.1,by omega,by intro; omega⟩

#print axioms reach
#print axioms fixed_reach
end
end ProjectB.Sharp
end

/-! ## Upper -/
section
/-!
Sharp support bounds for all nonnegative weights. The adaptive induction is
adapted from Project A's Terminal-Loss Weighted.lean, itself based on Project B's
AdaptiveVCV.lean. We reuse Project A's empty-reserve terminal bound and weighted
signing lemma, retaining the actual experiments and structural budgets. The change
is the positive part of the terminal coefficient, which also covers w > 1.
-/

open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.Sharp
open CacheReview TerminalLoss
noncomputable section

theorem value_eq_loss (k n s u : ℕ) (hn : 2 ≤ n) (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    value k n s u w = TerminalLoss.loss k n s u w := by
  induction s generalizing u w with
  | zero =>
    rw [value, TerminalLoss.loss, max_eq_left (sub_nonneg.mpr hw'), cap]
  | succ s ih =>
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [value, TerminalLoss.loss]
    simp only [ih u w hw hw', ih (u-1) (w/n) (by positivity)
      ((div_le_one (by positivity)).mpr (hw'.trans hn'))]

private lemma support_payoff {x y v b w : ℝ} (h : x ≤ y) (hx : x ≤ v)
    (hx₀ : 0 ≤ x) (hw : 0 ≤ w) (hv : max (1-w) 0 * v ≤ b) : x ≤ w * y + b :=
  calc
    x = w * x + (1 - w) * x := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h hw)
      ((mul_le_mul (le_max_left _ _) hx hx₀ (le_max_right _ _)).trans hv)

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

theorem support_vcv (x : Prog M X n (Output M X n)) (s h : ℕ)
    (hq : FiatShamir.signHashQueryBound M x s h)
    (t : View M X n) (l : List (M × X × X))
    (ht : Sound (model C d id) t) (hl : Tracks t l)
    (U : Finset (M × X × X)) (hU : Covers t U)
    (u : ℕ) (hu : U.card + h ≤ u) (hk : u ≤ Fintype.card (EvenNonce C)) :
    ∀ w : ℝ, 0 ≤ w →
    win (leftGame C d x t) ≤ w * win (rightGame C d x t l) +
      value (Fintype.card (EvenNonce C)) (Fintype.card (ZMod n)) s u w := by
  induction x using OracleComp.inductionOn generalizing s h t l U u with
  | pure z =>
    intro w hw
    apply support_payoff (terminal_win C d z t l ht) _ (win_nonneg _) hw (value_stop _ _ _ _ _)
    by_cases hz : u = 0
    · have he : U = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [ite_eq_left hz, ZMod.card]
      exact empty_reserve C d z t ht (fun a ha => by simpa [he] using hU a ha)
    · rw [ite_eq_right hz]
      exact win_le_one _
  | query_bind i f ih =>
    intro w hw
    simp only [FiatShamir.signHashQueryBound, isQueryBoundP_query_bind_iff] at hq
    rcases i with ((j|a)|m)
    · rw [left_unif, right_unif]
      apply mean_weighted
      intro v
      exact ih v s h ⟨hq.1.2 v, hq.2.2 v⟩ t l ht hl U hU u hu hk w hw
    · have hpos : 0 < h := by simpa using hq.2.1
      rw [left_hash, right_hash C d a f t l hl]
      apply pick_weighted
      intro e
      refine ih e s (h-1) ⟨hq.1.2 e, hq.2.2 e⟩ _ _ (sound_hash _ ht a e)
        (hl.hash a e) _ (covers_ask hU a e) u ?_ hk w hw
      have := Finset.card_insert_le a U
      omega
    · have spos : 0 < s := by simpa using hq.1.1
      cases s with
      | zero => omega
      | succ s =>
        rw [left_sign, right_sign, value]
        refine weighted_sign (model C d id) t m u U hU (by omega) w _ _ hw
          (fun k e => win (leftGame C d (f ((model C d id).com k,(model C d id).reply k e))
            (recordSign t (m,(model C d id).com k) e ((model C d id).reply k e))))
          (fun k e => win (rightGame C d (f ((model C d id).com k,(model C d id).reply k e))
            (recordSign t (m,(model C d id).com k) e ((model C d id).reply k e))
            ((m,(model C d id).com k)::l)))
          (fun _ _ => win_nonneg _) ?_ ?_
        · intro k e
          refine ih _ s h ⟨hq.1.2 _, hq.2.2 _⟩ _ _ (sound_sign _ ht m k e)
            (hl.sign _ _ _) _ (covers_sign hU _ _ _) u ?_ hk w hw
          have : (U.erase (m,(model C d id).com k)).card ≤ U.card := Finset.card_erase_le
          omega
        · intro k hp e
          refine ih _ s h ⟨hq.1.2 _, hq.2.2 _⟩ _ _ (sound_sign _ ht m k e)
            (hl.sign _ _ _) _ (covers_sign hU _ _ _) (u - 1) ?_ (by omega)
            _ (by positivity)
          · have := Finset.card_erase_add_one (hU _ hp)
            omega

theorem fixed_support (x : Prog M X n (Output M X n)) (s h : ℕ)
    (hq : FiatShamir.signHashQueryBound M x s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) (w : ℝ) (hw : 0 ≤ w) :
    win (leftGame C d x empty) ≤ w * win (rightGame C d x empty []) +
      value (Fintype.card (EvenNonce C)) n s h w := by
  simpa only [ZMod.card] using support_vcv C d x s h hq empty []
    (by simp [Sound, empty]) CacheReview.init.1 ∅ (by simp [Covers, pending, empty]) h
    (by simp) hh w hw

theorem upper (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) (s h : ℕ)
    (hq : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) (w : ℝ) (hw : 0 ≤ w) :
    (SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A).toReal -
    w * (SignatureAlg.unforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) (Bool × M))
        (adapt (scheme C (Bool × M)) A)).toReal ≤ value (Fintype.card (EvenNonce C)) n s h w := by
  rw [left_keys, right_keys, sub_le_iff_le_add']
  change win (do let d ← $ᵗ (EvenNonce C)
                 leftGame C d (A.main (publicKey C d)) empty) ≤
    w * win (do let d ← $ᵗ (EvenNonce C)
                rightGame C d (A.main (publicKey C d)) empty []) + _
  rw [win_uniform, win_uniform]
  exact mean_weighted _ _ _ _ (fun d => fixed_support C d (A.main (publicKey C d)) s h
    (hq (publicKey C d)) hh w hw)

#check upper
#print axioms support_vcv
#print axioms fixed_support
#print axioms value_eq_loss
#print axioms upper

end
end ProjectB.Sharp
end

/-! ## Maximum -/
section
/-! Exact maximum for the actual averaged typed games. No efficiency
restriction is placed on the pure functions in an OracleComp program. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.Sharp
open CacheReview RepeatCost TerminalLoss
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

abbrev Caller (M : Type) := SignatureAlg.StrongUnforgeableAdversary (scheme C M)

def Bounded (A : Caller C M) (s h : ℕ) :=
  ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h

def strong (A : Caller C M) : ℝ :=
  (SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A).toReal

def simulated (A : Caller C M) : ℝ :=
  win (experiment C (memoAdapt (scheme C (Bool × M)) A))

theorem ordinary_eq (A : Caller C M) :
    (SignatureAlg.unforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) (Bool × M))
        (adapt (scheme C (Bool × M)) A)).toReal = simulated C A := by
  rw [exact_advantage]
  rfl

theorem strong_le (A : Caller C M) : strong C A ≤ 1 := by
  unfold strong
  rw [left_keys]
  exact win_le_one _

theorem support_bound (A : Caller C M) (s h : ℕ) (hq : Bounded C A s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) (w : ℝ) (hw : 0 ≤ w) :
    strong C A - w * simulated C A ≤ value (Fintype.card (EvenNonce C)) n s h w := by
  rw [← ordinary_eq]
  exact upper C A s h hq hh w hw

theorem realise (m z : M) (s h : ℕ) (hh : h ≤ Fintype.card (EvenNonce C))
    (w : ℝ) (hw : 0 ≤ w)
    (hk : w ≤ 1 ∨ 2 ≤ Fintype.card (EvenNonce C))
    (ha : m ≠ z ∨ (w ≤ 1 ∧ 2 ≤ h)) :
    ∃ A : Caller C M, Bounded C A s h ∧
      strong C A - w * simulated C A = value (Fintype.card (EvenNonce C)) n s h w := by
  choose f hq hx using (fun d => fixed_reach C d m z s h hh w hw hk ha)
  refine ⟨promote C f, promote_budget C f s h hq, ?_⟩
  rw [← ordinary_eq, strong, left_keys, right_keys]
  change win (do let d ← $ᵗ (EvenNonce C)
                 leftGame C d ((promote C f).main (publicKey C d)) empty) -
    w * win (do let d ← $ᵗ (EvenNonce C)
                rightGame C d ((promote C f).main (publicKey C d)) empty []) = _
  rw [win_uniform, win_uniform]
  simp only [promote_key]
  change mean (fun d => win (leftGame C d (f d) empty)) -
    w * mean (fun d => win (rightGame C d (f d) empty [])) = _
  rw [lin_mean]
  change mean (fun d => gap C d (f d) empty [] w) = _
  rw [funext hx, mean_const]

def scores (M : Type) [DecidableEq M] (s h : ℕ) (w : ℝ) : Set ℝ :=
  {b | ∃ A : Caller C M, Bounded C A s h ∧ strong C A - w * simulated C A = b}

/-- The maximizing caller may depend on the weight, but is shared by the two games. -/
theorem maximum (m z : M) (s h : ℕ) (hh : h ≤ Fintype.card (EvenNonce C))
    (w : ℝ) (hw : 0 ≤ w)
    (hk : w ≤ 1 ∨ 2 ≤ Fintype.card (EvenNonce C))
    (ha : m ≠ z ∨ (w ≤ 1 ∧ 2 ≤ h)) :
    IsGreatest (scores C M s h w) (value (Fintype.card (EvenNonce C)) n s h w) := by
  refine ⟨realise C m z s h hh w hw hk ha, ?_⟩
  rintro _ ⟨A,hq,rfl⟩
  exact support_bound C A s h hq hh w hw

theorem sharp_loss (m z : M) (s h : ℕ) (hh : h ≤ Fintype.card (EvenNonce C))
    (ha : m ≠ z ∨ 2 ≤ h) :
    IsGreatest (scores C M s h 1) (loss (Fintype.card (EvenNonce C)) n s h 1) := by
  rw [← value_eq_loss _ _ _ _ (Fact.out : n.Prime).two_le 1 zero_le_one le_rfl]
  exact maximum C m z s h hh 1 zero_le_one (Or.inl le_rfl) (ha.imp_right (fun v => ⟨le_rfl,v⟩))

theorem sharp_all [Nontrivial M] (s h : ℕ) (hh : h ≤ Fintype.card (EvenNonce C)) :
    IsGreatest (scores C M s h 1) (loss (Fintype.card (EvenNonce C)) n s h 1) := by
  obtain ⟨m,z,hne⟩ := exists_pair_ne M
  exact sharp_loss C m z s h hh (Or.inl hne)

theorem exact_support [Nontrivial M] (hk : 2 ≤ Fintype.card (EvenNonce C)) (s h : ℕ)
    (hh : h ≤ Fintype.card (EvenNonce C)) (w : ℝ) (hw : 0 ≤ w) :
    IsGreatest (scores C M s h w) (value (Fintype.card (EvenNonce C)) n s h w) := by
  obtain ⟨m,z,hne⟩ := exists_pair_ne M
  exact maximum C m z s h hh w hw (Or.inr hk) (Or.inl hne)

#check exact_support
#check sharp_loss
#check sharp_all
#print axioms ordinary_eq
#print axioms strong_le
#print axioms support_bound
#print axioms realise
#print axioms maximum
#print axioms sharp_loss
#print axioms sharp_all
#print axioms exact_support
end
end ProjectB.Sharp
end

/-! ## Consequence -/
section
/-! Exactness in the original extended-nonnegative-real type and a weighted
lower bound feeding the same VCVio forking theorem as Project A's ComposeWin.
No assertion of optimality is made for forking, extraction or running time. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
open FiatShamir.Stateful
open scoped ENNReal
namespace ProjectB.Sharp
open RepeatCost TerminalLoss
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

/-- Equality in the exact statement of memo_win for a single caller. -/
theorem tight_memo [Nontrivial M] (s h : ℕ) (hh : h ≤ Fintype.card (EvenNonce C)) :
    ∃ A : Caller C M, (∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h) ∧
      let B := memoAdapt (scheme C (Bool × M)) A
      (∀ pk, FiatShamir.signHashQueryBound (Bool × M) (B.main pk) s h) ∧
      SignatureAlg.strongUnforgeableAdvantage
        (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A =
        Pr{let b ← experiment C B}[b = true] + winPenalty C s h := by
  obtain ⟨A,hq,he⟩ := (sharp_all C (M:=M) s h hh).1
  refine ⟨A,hq,memo_budget _ A s h hq,?_⟩
  have hn : 0 ≤ loss (Fintype.card (EvenNonce C)) n s h 1 := by
    simpa using initial_le (Fintype.card (EvenNonce C)) n s h 1
  rw [one_mul,sub_eq_iff_eq_add'] at he
  have hs : SignatureAlg.strongUnforgeableAdvantage
        (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A ≠ ⊤ := by
    rw [left_keys]
    exact prEvent_ne_top _
  apply (ENNReal.toReal_eq_toReal_iff' hs
    (ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, ENNReal.ofReal_ne_top⟩)).mp
  rw [ENNReal.toReal_add (prEvent_ne_top _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hn]
  exact he

def certified (A : Caller C M) (s h : ℕ) (w : ℝ) : ℝ≥0∞ :=
  max (SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A - winPenalty C s h)
    (ENNReal.ofReal ((strong C A - value (Fintype.card (EvenNonce C)) n s h w) / w))

theorem weighted_transfer (A : Caller C M) (s h : ℕ) (hq : Bounded C A s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) (w : ℝ) (hw : 0 < w) :
    let B := memoAdapt (scheme C (Bool × M)) A
    (∀ pk, FiatShamir.signHashQueryBound (Bool × M) (B.main pk) s h) ∧
    certified C A s h w ≤ Pr{let b ← experiment C B}[b = true] := by
  obtain ⟨hb,hc⟩ := memo_win C A s h hq hh
  refine ⟨hb,max_le (tsub_le_iff_right.mpr hc) ?_⟩
  have hd : (strong C A - value (Fintype.card (EvenNonce C)) n s h w) / w ≤ simulated C A := by
    rw [div_le_iff₀ hw, mul_comm]
    linarith only [support_bound C A s h hq hh w hw.le]
  have hx := ENNReal.ofReal_le_ofReal hd
  unfold simulated win at hx
  rwa [ENNReal.ofReal_toReal (prEvent_ne_top _)] at hx

theorem weighted_reduction (A : Caller C M) (s h : ℕ) (hq : Bounded C A s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) (w : ℝ) (hw : 0 < w) :
    let B := memoAdapt (scheme C (Bool × M)) A
    let a := certified C A s h w
    a * (a / (h + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv (ZMod n)) ≤
      Pr{let x ← (dlogExperiment C (dlogOfKeyRecovery C
        (FiatShamir.cmaReduction (sigma C) (keyGen C) (Bool × M)
          (simTranscript C) B h)))}[x = true] := by
  let B := memoAdapt (scheme C (Bool × M)) A
  obtain ⟨hb,cmp⟩ := weighted_transfer C A s h hq hh w hw
  have hf := cmaSim_signedFreshAdv_le_fork (sigma C) (keyGen C) (Bool × M) B
    (simTranscript C) s h hb
  have he := FiatShamir.euf_nma_bound (sigma C) (keyGen C) (Bool × M)
    (sigma_speciallySound C)
    (FiatShamir.cmaToNmaAdv (sigma C) (keyGen C) (Bool × M) (simTranscript C) B) h
  rw [hardRelationExperiment_eq_dlog] at he
  have lower := cmp.trans hf
  refine le_trans ?_ he
  gcongr

#check tight_memo
#check weighted_reduction
#print axioms tight_memo
#print axioms weighted_transfer
#print axioms weighted_reduction
end
end ProjectB.Sharp
end

/-! ## SingleHash -/
section
/-! A constraint beyond the additive loss, obtained by changing the slope. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp
namespace ProjectB.Sharp
noncomputable section

/-- At this weight a reserved challenge and a fresh challenge give equal
discounted payoffs, whatever the remaining signing allowance. -/
lemma balance (k n s : ℕ) (hn : 2 ≤ n) :
    value k n s 1 ((n:ℝ)/(n+1)) = 1 / ((n:ℝ)+1) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : 1 - (n:ℝ)/(n+1) = 1/(n+1:ℝ) := by field_simp; ring
  induction s with
  | zero =>
    rw [value, he, max_eq_left (by positivity)]
    simp
  | succ s ih =>
    have hd : 1 - (n:ℝ)/(n+1)/n = n/(n+1:ℝ) := by field_simp; ring
    rw [value, ih, Nat.sub_self, value_empty, hd, max_eq_left (show (0:ℝ) ≤ (n:ℝ)/(n+1) by positivity),
      show (n:ℝ)/(n+1)*(1/n) = 1/(n+1) by field_simp, max_self, sub_self, mul_zero, add_zero]

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

theorem single_hash (A : Caller C M) (s : ℕ) (hq : Bounded C A s 1) :
    strong C A - simulated C A ≤ (1 - strong C A) / n := by
  have hn := (Fact.out : n.Prime).two_le
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hu := support_bound C A s 1 hq Fintype.card_pos ((n:ℝ)/(n+1)) (by positivity)
  rw [balance _ _ _ hn] at hu
  field_simp at hu ⊢
  linarith

theorem single_hash_full (A : Caller C M) (s : ℕ) (hq : Bounded C A s 1)
    (hx : strong C A = 1) : simulated C A = 1 := by
  have hu := single_hash C A s hq
  rw [hx, sub_self, zero_div] at hu
  exact le_antisymm (win_le_one _) (sub_nonpos.mp hu)

#check single_hash
#print axioms balance
#print axioms single_hash
#print axioms single_hash_full
end
end ProjectB.Sharp
end

/-! ## OneTwo -/
section
/-! Exact scalar tradeoff for one signature and two external hash queries. -/
namespace ProjectB.Sharp
noncomputable section

def price12 (k n : ℕ) : ℝ := (2:ℝ) / k * (1 - 1 / (n:ℝ))

private theorem one_two_max (k n : ℕ) (hn : 2 ≤ n) (w : ℝ) (hw : 0 ≤ w) :
    value k n 1 2 w =
      max (1 - w) 0 + 2 / (k:ℝ) * (max (1 - w/n) 0 - max (1 - w) 0) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hc : max (1 - w) 0 ≤ max (1 - w/n) 0 :=
    max_le_max (sub_le_sub_left (div_le_self hw hn') _) le_rfl
  simp [value, max_eq_right hc]

theorem one_two_value (k n : ℕ) (hn : 2 ≤ n) (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    value k n 1 2 w = 1 - w + w * price12 k n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [one_two_max k n hn w hw, max_eq_left (sub_nonneg.mpr hw'),
    max_eq_left (sub_nonneg.mpr ((div_le_self hw hn').trans hw'))]
  unfold price12
  ring

theorem one_two_mid (k n : ℕ) (hn : 2 ≤ n) (w : ℝ) (hw : 1 ≤ w) (hw' : w ≤ n) :
    value k n 1 2 w = 2 / (k:ℝ) * (1 - w/n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [one_two_max k n hn w (zero_le_one.trans hw), max_eq_right (sub_nonpos.mpr hw),
    max_eq_left (sub_nonneg.mpr ((div_le_one hn').mpr hw')), sub_zero, zero_add]

theorem one_two_high (k n : ℕ) (hn : 2 ≤ n) (w : ℝ) (hw : (n:ℝ) ≤ w) :
    value k n 1 2 w = 0 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := zero_lt_one.trans_le hn'
  rw [one_two_max k n hn w (hn0.le.trans hw), max_eq_right (sub_nonpos.mpr (hn'.trans hw)),
    max_eq_right (sub_nonpos.mpr ((one_le_div hn0).mpr hw)), sub_zero, mul_zero, zero_add]

theorem one_two_weight_n (k n : ℕ) (hn : 2 ≤ n) : value k n 1 2 (n:ℝ) = 0 :=
  one_two_high k n hn n le_rfl

theorem one_two_pair {x y p : ℝ} (he : x - (1/2:ℝ)*y = 1 - 1/2 + 1/2*p)
    (hu : x - 1*y ≤ p) (hx : x ≤ 1) : x = 1 ∧ y = 1 - p := by
  constructor <;> linarith

#print axioms one_two_value
#print axioms one_two_mid
#print axioms one_two_high
#print axioms one_two_weight_n
#print axioms one_two_pair
end
end ProjectB.Sharp
end

/-! ## Corners -/
section
/-! The two nonzero corners for one signature and two hashes.
The support theorem supplies one shared caller for each equality. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.Sharp
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

theorem constraints12 (A : Caller C M) (hq : Bounded C A 1 2)
    (hk : 2 ≤ Fintype.card (EvenNonce C)) :
    strong C A ≤ 1 ∧ strong C A - 1 * simulated C A ≤ price12 (Fintype.card (EvenNonce C)) n ∧
    strong C A ≤ (n:ℝ) * simulated C A := by
  have hn := (Fact.out : n.Prime).two_le
  have hu := support_bound C A 1 2 hq hk 1 zero_le_one
  have hv := support_bound C A 1 2 hq hk n (by positivity)
  rw [one_two_value _ _ hn _ zero_le_one le_rfl, sub_self, zero_add, one_mul (price12 _ _)] at hu
  rw [one_two_weight_n _ _ hn] at hv
  exact ⟨strong_le C A, hu, sub_nonpos.mp hv⟩

theorem corner_full (m : M) (hk : 2 ≤ Fintype.card (EvenNonce C)) :
    ∃ A : Caller C M, Bounded C A 1 2 ∧ strong C A = 1 ∧
      simulated C A = 1 - price12 (Fintype.card (EvenNonce C)) n := by
  obtain ⟨A,hq,he⟩ := realise C m m 1 2 hk (1/2) (by norm_num) (Or.inr hk)
    (Or.inr ⟨by norm_num,le_rfl⟩)
  rw [one_two_value _ _ (Fact.out : n.Prime).two_le _ (by norm_num) (by norm_num)] at he
  obtain ⟨hx,hu,_⟩ := constraints12 C A hq hk
  exact ⟨A,hq,one_two_pair he hu hx⟩

private theorem middle_eq (x y r a : ℝ) (hr : 1 < r)
    (he : x - ((1+r)/2) * y = a * (1 - (1+r)/2/r))
    (hu : x - 1*y ≤ a * (1 - 1/r)) (hv : x ≤ r*y) :
    x = a ∧ y = a / r := by
  have hr0 : r ≠ 0 := by linarith
  have hsplit : a * (1 - (1+r)/2/r) = a * (1 - 1/r)/2 := by field_simp; ring
  rw [hsplit] at he
  have h1 : x = r*y := by linarith
  have h2 : x - 1*y = a * (1 - 1/r) := by linarith
  have h3 : (r-1)*y = (r-1)*(a/r) := by
    calc
      _ = x - 1*y := by rw [h1]; ring
      _ = _ := by rw [h2]; field_simp
  have hy : y = a/r := mul_left_cancel₀ (sub_ne_zero.mpr hr.ne') h3
  exact ⟨by rw [h1,hy]; field_simp,hy⟩

theorem corner_hit [Nontrivial M] (hk : 2 ≤ Fintype.card (EvenNonce C)) :
    ∃ A : Caller C M, Bounded C A 1 2 ∧ strong C A = 2 / (Fintype.card (EvenNonce C) : ℝ) ∧
      simulated C A = 2 / (Fintype.card (EvenNonce C) : ℝ) / n := by
  have hn := (Fact.out : n.Prime).two_le
  have hr : (1:ℝ) < n := by exact_mod_cast (Fact.out : n.Prime).one_lt
  obtain ⟨A,hq,he⟩ := (exact_support C (M:=M) hk 1 2 hk ((1+n)/2) (by positivity)).1
  rw [one_two_mid _ _ hn _ (by linarith) (by linarith)] at he
  obtain ⟨_,hu,hv⟩ := constraints12 C A hq hk
  exact ⟨A,hq,middle_eq _ _ _ _ hr he hu hv⟩

#check constraints12
#check corner_full
#check corner_hit
#print axioms constraints12
#print axioms corner_full
#print axioms corner_hit
end
end ProjectB.Sharp
end

/-! ## Example -/
section
/-! The exact gap at the requested budgets, simplified using the number
of normalized nonces in the pinned curve interface. -/
open Taproot Taproot.BIP340Security
namespace ProjectB.Sharp
noncomputable section
variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

omit [DecidableEq X] in
theorem price_eq : price12 (Fintype.card (EvenNonce C)) n = 4 / (n:ℝ) := by
  have hn : 1 ≤ n := (Fact.out : n.Prime).one_lt.le
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (Fact.out : n.Prime).pos
  have hk : (0:ℝ) < Fintype.card (EvenNonce C) := by exact_mod_cast Fintype.card_pos
  have hc : (2:ℝ) * Fintype.card (EvenNonce C) = n - (1:ℝ) := by
    have H := congrArg (fun x : ℕ => (x:ℝ)) (two_mul_card_evenNonce C)
    simpa [Nat.cast_sub hn] using H
  unfold price12
  field_simp
  linarith

theorem sharp12 (m : M) (hk : 2 ≤ Fintype.card (EvenNonce C)) :
    IsGreatest (scores C M 1 2 1) (4 / (n:ℝ)) ∧
    ∃ A : Caller C M, Bounded C A 1 2 ∧ strong C A = 1 ∧ simulated C A = 1 - 4 / (n:ℝ) := by
  rw [← price_eq C]
  obtain ⟨A,hq,hx,hy⟩ := corner_full C m hk
  refine ⟨⟨⟨A,hq,?_⟩,?_⟩,A,hq,hx,hy⟩
  · rw [hx,hy]; ring
  · rintro b ⟨B,hb,rfl⟩
    exact (constraints12 C B hb hk).2.1

#check sharp12
#print axioms price_eq
#print axioms sharp12
end
end ProjectB.Sharp
end
