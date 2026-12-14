import TwoLabels

/-!
Refinement for h ≤ |K|. Track only hash addresses not yet signed.
A matching challenge at such an address consumes that address permanently.
-/
namespace TwoLabels

variable {M C K D R : Type} [Fintype K] [Nonempty K] [Fintype D] [Nonempty D]

/-- At one prequeried address we can couple the challenge with chance 1/d. -/
def hitCost (d : ℕ) (b : ℚ) := b + (1 - b) * (1 - 1 / (d : ℚ))

/-- u is the number of unspent addresses (including unused hash allowance),
s the remaining signatures. The argument order makes termination structural. -/
def cost (k d : ℕ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | s+1, u => cost k d s u +
    (u : ℚ) / k * (hitCost d (cost k d s (u-1)) - cost k d s u)

lemma hit_mono {d : ℕ} {a b : ℚ} (h : a ≤ b) : hitCost d a ≤ hitCost d b := by
  unfold hitCost
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show (0:ℚ) ≤ 1 / d by positivity)]

lemma cost_valid {k d : ℕ} (hk : 0 < k) (hd : 0 < d) (s u : ℕ) (hu : u ≤ k) :
    0 ≤ cost k d s u ∧ cost k d s u ≤ hitCost d (cost k d s (u-1)) ∧
    cost k d s u ≤ 1 := by
  have hd1 : (1:ℚ) ≤ d := by exact_mod_cast hd
  have hdf : (0:ℚ) ≤ 1 - 1 / d := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hd1)
  induction s generalizing u with
  | zero =>
    simp only [cost, hitCost]
    constructor
    · exact le_rfl
    constructor <;> linarith
  | succ s ih =>
    have inc (v : ℕ) (hv : v ≤ k) :
        cost k d s v ≤ cost k d (s+1) v ∧
        cost k d (s+1) v ≤ hitCost d (cost k d s (v-1)) := by
      have hh := sub_nonneg.mpr (ih v hv).2.1
      have hq : (v : ℚ) / k ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hv)
      rw [cost]
      exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) hh),
        by linarith [mul_le_mul_of_nonneg_right hq hh]⟩
    have hu' : u-1 ≤ k := by omega
    refine ⟨(ih u hu).1.trans (inc u hu).1, (inc u hu).2.trans (hit_mono (inc _ hu').1),
      (inc u hu).2.trans ?_⟩
    unfold hitCost
    nlinarith [mul_nonneg (sub_nonneg.mpr (ih _ hu').2.2)
      (show (0:ℚ) ≤ 1 / d by positivity)]

variable [DecidableEq M] [DecidableEq C] [DecidableEq R]
variable (P : Protocol K C D R)

/-- An address can matter only before it has ever been signed. -/
def pending (t : State M C D R) (a : Addr M C) : Prop :=
  t.S a = none ∧ (t.H a).isSome = true

/-- U covers all currently pending addresses. -/
def Covers (t : State M C D R) (U : Finset (Addr M C)) :=
  ∀ a, pending t a → a ∈ U

omit [Fintype D] [Nonempty D] [DecidableEq R] in
lemma covers_ask {t : State M C D R} {U : Finset (Addr M C)} (hu : Covers t U)
    (a : Addr M C) (e : D) : Covers (recordHash t a e) (insert a U) := by
  intro b hb
  by_cases he : b = a
  · exact Finset.mem_insert.mpr (.inl he)
  · apply Finset.mem_insert.mpr
    right
    apply hu b
    unfold recordHash at hb
    split at hb
    · exact hb
    · simpa [pending, he] using hb

omit [Fintype D] [Nonempty D] [DecidableEq R] in
lemma covers_sign {t : State M C D R} {U : Finset (Addr M C)} (hu : Covers t U)
    (a : Addr M C) (e : D) (r : R) : Covers (recordSign t a e r) (U.erase a) := by
  intro b hb
  by_cases he : b = a
  · simp [pending, recordSign, he] at hb
  · exact Finset.mem_erase.mpr ⟨he, hu b (by simpa [pending, recordSign, he] using hb)⟩

omit [DecidableEq M] [DecidableEq C] [DecidableEq R] [Fintype K] [Nonempty K] in
lemma compare_step (t : State M C D R) (m : M) (k : K)
    (f g : D → ℚ) (b c : ℚ) (hf : ∀ i, f i ≤ 1) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ i, f i ≤ g i + b)
    (h' : pending t (m,P.com k) → ∀ i, f i ≤ g i + c) :
    draw (visible t (m,P.com k)) f ≤ draw (t.S (m,P.com k)) g +
      (b + if t.S (m,P.com k) = none ∧ (t.H (m,P.com k)).isSome = true
       then hitCost (Fintype.card D) c - b else 0) := by
  unfold visible
  cases hs : t.S (m,P.com k) with
  | some e => simpa [draw] using h e
  | none =>
    cases hh : t.H (m,P.com k) with
    | some e =>
      have hd := diagonal f g e c (hf e) hg (h' ⟨hs, by simp [hh]⟩ e)
      simp only [Option.none_or, draw, Option.isSome_some, and_self, ite_true]
      unfold hitCost
      linarith
    | none =>
      simpa only [Option.none_or, Option.isSome_none, Bool.false_eq_true, and_false, ite_false,
        add_zero, draw_add] using draw_mono (none : Option D) h

end TwoLabels
