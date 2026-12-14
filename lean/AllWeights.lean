import Low

/-! The profile is a finite mean over independent draws. A state consists of the
indices still unobserved, with the weight divided by n at each new discovery.
This file proves an identity for the scalar recurrence used by Sharp. -/
namespace ProjectB.Revision
open ProjectB.Sharp
noncomputable section

/-- At the last discovery the two available payoffs are keeping the last
mark and using the post-hit blind test. The larger one is taken on this event. -/
def terminal (n u : ℕ) (w : ℝ) : ℝ :=
  if u = 0 then max (max (1-w*n) 0) (max (1-w) 0 * (1/n)) else max (1-w) 0

/-- Each layer averages the k equally likely choices, with replacement. -/
def average (k n : ℕ) : ℕ → Finset (Fin k) → ℝ → ℝ
  | 0, U, w => terminal n U.card w
  | s+1, U, w =>
    (∑ i : Fin k, if i ∈ U then average k n s (U.erase i) (w/n)
                   else average k n s U w) / k

private lemma mix_le {a b p : ℝ} (hp : p ≤ 1) :
    b + p * (max b a - b) ≤ max b a := by
  have := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (le_max_left b a))
  linarith

theorem hit_dominates (k n s u : ℕ) (hn : 2 ≤ n) (hu : 2 ≤ u) (huk : u ≤ k)
    (w : ℝ) (hw : 0 ≤ w) :
    value k n s u w ≤ value k n s (u-1) (w/n) := by
  have kp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hp : (u : ℝ)/k ≤ 1 :=
    (div_le_one kp).mpr (by exact_mod_cast huk)
  induction s with
  | zero =>
    simp only [value, ite_eq_right (show u ≠ 0 by omega), ite_eq_right (show u-1 ≠ 0 by omega), mul_one]
    exact max_le_max (sub_le_sub_left (div_le_self hw
      (by exact_mod_cast (show 1 ≤ n by omega))) _) le_rfl
  | succ s ih =>
    rw [value]
    exact (mix_le hp).trans (max_le (ih.trans (value_step _ _ _ _ _))
      (value_step _ _ _ _ _))

private lemma last_max (k n s : ℕ) (hk : 0 < k) (w : ℝ) :
    max (value k n s 1 w) (value k n s 0 (w/n)) =
      max (max (1-w) 0) (max (1-w/n) 0 * (1/n)) := by
  have hp : ((1 : ℕ) : ℝ)/k ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
  simp only [value_empty]
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    induction s with
    | zero => simp [value]
    | succ s ih =>
      rw [value, Nat.sub_self, value_empty]
      exact (mix_le hp).trans (max_le ih (le_max_right _ _))
  · have hs := value_stop k n s 1 w
    simp only [ite_false, one_ne_zero, mul_one] at hs
    exact max_le_max hs le_rfl

private lemma mean_split (k : ℕ) (hk : 0 < k) (U : Finset (Fin k)) (a b : ℝ) :
    (∑ i : Fin k, if i ∈ U then a else b) / k =
      b + (U.card : ℝ)/k * (a-b) := by
  have hr : ∀ i : Fin k, (if i ∈ U then a else b) =
      b + (if i ∈ U then a-b else 0) := by
    intro i
    split <;> ring
  simp_rw [hr]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  have hU : Finset.univ.filter (fun i => i ∈ U) = U := by ext; simp
  rw [hU, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul]
  have : (k : ℝ) ≠ 0 := by positivity
  field_simp

private lemma average_empty (k n s : ℕ) (hk : 0 < k) (w : ℝ) :
    average k n s ∅ w = terminal n 0 w := by
  induction s with
  | zero => simp [average]
  | succ s ih =>
    simp only [average, Finset.notMem_empty, ite_false, ih, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp

/-- For every positive number of marks and every nonnegative weight the
finite average equals the support recurrence. No spare-message assumption
is needed for this numerical identity. -/
theorem average_eq (k n s : ℕ) (hn : 2 ≤ n) (U : Finset (Fin k)) (hu : 0 < U.card)
    (w : ℝ) (hw : 0 ≤ w) :
    average k n s U w = value k n s U.card w := by
  induction s generalizing U w with
  | zero => simp [average, terminal, value, hu.ne']
  | succ s ih =>
    have huk : U.card ≤ k := by simpa using Finset.card_le_univ U
    have hk : 0 < k := hu.trans_le huk
    let a := max (value k n s U.card w) (value k n s (U.card-1) (w/n))
    have step : ∀ i ∈ U, average k n s (U.erase i) (w/n) = a := by
      intro i hi
      have her := Finset.card_erase_of_mem hi
      unfold a
      by_cases last : U.card = 1
      · have he : U.erase i = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [he, average_empty k n s hk, last, Nat.sub_self, last_max k n s hk]
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        simp [terminal, div_mul_cancel₀ _ hn0]
      · have many : 2 ≤ U.card := by omega
        rw [ih _ (by omega) _ (by positivity), her,
            max_eq_right (hit_dominates k n s U.card hn many huk w hw)]
    rw [average, ih U hu w hw]
    have term : ∀ i : Fin k, (if i ∈ U then average k n s (U.erase i) (w/n)
        else value k n s U.card w) = if i ∈ U then a else value k n s U.card w := by
      intro i
      by_cases hi : i ∈ U
      · simp only [ite_eq_left hi, step i hi]
      · simp only [ite_eq_right hi]
    simp_rw [term]
    rw [mean_split k hk, value]

#print axioms hit_dominates
#print axioms average_eq
end
end ProjectB.Revision

open Taproot Taproot.BIP340Security
namespace ProjectB.Revision
open ProjectB.Sharp

/-- Compose with the typed games. The finite average depends only on
the size of the set of marks, even when the score is attained. -/
theorem average_maximum {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]
    (m z : M) (s : ℕ) (U : Finset (Fin (Fintype.card (EvenNonce C))))
    (hu : 0 < U.card) (w : ℝ) (hw : 0 ≤ w)
    (hk : w ≤ 1 ∨ 2 ≤ Fintype.card (EvenNonce C))
    (ha : m ≠ z ∨ (w ≤ 1 ∧ 2 ≤ U.card)) :
    IsGreatest (scores C M s U.card w)
      (average (Fintype.card (EvenNonce C)) n s U w) := by
  rw [average_eq _ _ _ (Fact.out : n.Prime).two_le U hu w hw]
  exact ProjectB.Sharp.maximum C m z s U.card (by simpa using Finset.card_le_univ U) w hw hk ha

#print axioms average_maximum
end ProjectB.Revision
