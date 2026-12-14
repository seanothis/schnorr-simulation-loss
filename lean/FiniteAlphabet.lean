import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Independent check of the deterministic core of equation (33).
No assumption of independence across slots. No VCVio imports.
The conditional answer probabilities and their relation to actual
replay are inputs for the averaging step, not a game theorem. -/
namespace ProjectA.FiniteAlphabet

open Finset
noncomputable section

/-- An interpolation proof. For a new probability r, combine the old
bound at k+1 with weight 1-r and that at k with weight r. -/
theorem moment {α : Type} (s : Finset α) (p : α → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (k : ℕ) :
    2 * k * (∑ i ∈ s, p i) - k * ((k:ℝ) + 1) ≤
      (∑ i ∈ s, p i)^2 - ∑ i ∈ s, (p i)^2 := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [sum_empty, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
    exact sub_nonpos.mpr (by positivity)
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have r := hp a
    cases k with
    | zero =>
      have t := mul_nonneg r.1 (Finset.sum_nonneg (s := s) (fun i _ => (hp i).1))
      have u := ih 0
      simp only [Nat.cast_zero] at u ⊢
      linarith only [u, t]
    | succ k =>
      have u := mul_le_mul_of_nonneg_left (ih (k+1)) (sub_nonneg.mpr r.2)
      have v := mul_le_mul_of_nonneg_left (ih k) r.1
      simp only [Nat.cast_succ] at u ⊢
      linarith only [u, v]

/-- Ordered pairs, excluding the diagonal, including both directions. -/
def distinctMass {α : Type} [DecidableEq α] (s : Finset α) (p : α → ℝ) :=
  ∑ e ∈ s, ∑ f ∈ s.erase e, p e * p f

theorem distinct_eq {α : Type} [DecidableEq α] (s : Finset α) (p : α → ℝ) :
    distinctMass s p = (∑ i ∈ s, p i)^2 - ∑ i ∈ s, (p i)^2 := by
  unfold distinctMass
  rw [sq, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum, ← Finset.sum_erase_add _ _ hi]
  ring

/-- Arbitrary finite weighted prefixes. The total weight is h, one
unit of probability for each position including unreached prefixes.
The assumptions express the selected-mass lower bound and inclusion
of these distinct pairs in the success probability gamma. -/
theorem finite_average {α β : Type} [DecidableEq α]
    (s : Finset α) (b : Finset β) (w : β → ℝ) (p : β → α → ℝ)
    (hw : ∀ j ∈ b, 0 ≤ w j) (hp : ∀ j ∈ b, ∀ e, 0 ≤ p j e ∧ p j e ≤ 1)
    (h n v gamma : ℝ) (hn : 0 < n) (hwSum : ∑ j ∈ b, w j = h)
    (hq : n*v ≤ ∑ j ∈ b, w j * ∑ e ∈ s, p j e)
    (hpair : (∑ j ∈ b, w j * distinctMass s (p j)) ≤ n^2 * gamma)
    (k : ℕ) :
    (2*k*n*v - h*k*((k:ℝ)+1))/n^2 ≤ gamma := by
  have hh : (∑ j ∈ b, w j * (2*k*(∑ e ∈ s, p j e) - k*((k:ℝ)+1))) ≤
        ∑ j ∈ b, w j * distinctMass s (p j) := by
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hw j hj)
    rw [distinct_eq]
    exact moment s _ (hp j hj) k
  have ht := hh.trans hpair
  simp_rw [mul_sub, mul_left_comm (w _) (2*(k:ℝ))] at ht
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hwSum] at ht
  apply (div_le_iff₀ (sq_pos_of_pos hn)).2
  have hv := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*(k:ℝ))
  linarith only [hv, ht]

/-- At a fractional mean z = k+r the lower line is realised by
k ones, one entry r and zeros. This statement concerns just the
scalar mass, without asserting a realisable caller. -/
theorem scalar_identity (k r : ℝ) :
    (k+r)^2 - (k+r^2) = 2*k*(k+r) - k*(k+1) ∧
    2*k*(k+r) - k*(k+1) - (k+r)*(k+r-1) = r*(1-r) := by
  constructor <;> ring

#print axioms moment
#print axioms distinct_eq
#print axioms finite_average
#print axioms scalar_identity
end
end ProjectA.FiniteAlphabet
