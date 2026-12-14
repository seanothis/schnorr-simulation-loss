import Sharp

/-! Shape of the optimal weighted score for positive hash budgets.
This proves numerical conditions only. It does not construct probability
laws or identify the score with a divergence on the game transcripts. -/
open Taproot Taproot.BIP340Security
namespace ProjectB.Audit
open ProjectB.Sharp
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X)

private theorem y_nonneg {M : Type} [DecidableEq M] (A : Caller C M) :
    0 ≤ simulated C A := by
  rw [← ordinary_eq]
  exact ENNReal.toReal_nonneg

theorem profile_jensen (M : Type) [DecidableEq M] [Nontrivial M]
    (hk : 2 ≤ Fintype.card (EvenNonce C)) (s h : ℕ)
    (hh : h ≤ Fintype.card (EvenNonce C))
    (u v t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let V := value (Fintype.card (EvenNonce C)) n s h
    V (t*u + (1-t)*v) ≤ t * V u + (1-t) * V v := by
  have ht0 := sub_nonneg.mpr ht'
  have hw := add_nonneg (mul_nonneg ht hu) (mul_nonneg ht0 hv)
  obtain ⟨A,hq,ha⟩ := (exact_support C (M := M) hk s h hh _ hw).1
  dsimp only
  rw [← ha]
  calc
    _ = t * (strong C A - u * simulated C A) +
        (1-t) * (strong C A - v * simulated C A) := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (support_bound C A s h hq hh u hu) ht)
      (mul_le_mul_of_nonneg_left (support_bound C A s h hq hh v hv) ht0)

theorem profile_antitone (M : Type) [DecidableEq M] [Nontrivial M]
    (hk : 2 ≤ Fintype.card (EvenNonce C)) (s h : ℕ)
    (hh : h ≤ Fintype.card (EvenNonce C))
    (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
    value (Fintype.card (EvenNonce C)) n s h v ≤
      value (Fintype.card (EvenNonce C)) n s h u := by
  obtain ⟨A,hq,ha⟩ := (exact_support C (M := M) hk s h hh v (hu.trans huv)).1
  rw [← ha]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right huv (y_nonneg C A)) _).trans
    (support_bound C A s h hq hh u hu)

theorem profile_bounds (M : Type) [DecidableEq M] [Nontrivial M]
    (hk : 2 ≤ Fintype.card (EvenNonce C)) (s h : ℕ)
    (hp : 0 < h) (hh : h ≤ Fintype.card (EvenNonce C))
    (w : ℝ) (hw : 0 ≤ w) :
    let V := value (Fintype.card (EvenNonce C)) n s h
    max (1-w) 0 ≤ V w ∧ V w ≤ 1 := by
  constructor
  · simpa [hp.ne'] using value_stop (Fintype.card (EvenNonce C)) n s h w
  · obtain ⟨A,_,ha⟩ := (exact_support C (M := M) hk s h hh w hw).1
    rw [← ha]
    exact (sub_le_self _ (mul_nonneg hw (y_nonneg C A))).trans (strong_le C A)

theorem profile_zero (M : Type) [DecidableEq M] [Nontrivial M]
    (hk : 2 ≤ Fintype.card (EvenNonce C)) (s h : ℕ)
    (hp : 0 < h) (hh : h ≤ Fintype.card (EvenNonce C)) :
    value (Fintype.card (EvenNonce C)) n s h 0 = 1 := by
  obtain ⟨hl,hu⟩ := profile_bounds C M hk s h hp hh 0 le_rfl
  exact le_antisymm hu (by simpa using hl)

#print axioms profile_jensen
#print axioms profile_antitone
#print axioms profile_bounds
#print axioms profile_zero
end
end ProjectB.Audit
