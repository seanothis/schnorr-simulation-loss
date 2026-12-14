import Low

/-! A consequence of the exact support function for the review manuscript.
The same caller works throughout the closed unit interval. -/
open Taproot Taproot.BIP340Security

namespace ProjectB.Manuscript
open ProjectB.Sharp

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

/-- With two or more external hashes, a single caller with certain strong
success maximises every score of weight between zero and one. -/
theorem full_success (m : M) (s h : ℕ) (h2 : 2 ≤ h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    ∃ A : Caller C M, Bounded C A s h ∧ strong C A = 1 ∧
      simulated C A = 1 - value (Fintype.card (EvenNonce C)) n s h 1 ∧
      ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
        strong C A - w * simulated C A =
          value (Fintype.card (EvenNonce C)) n s h w := by
  obtain ⟨A,hq,he⟩ := realise C m m s h hh (1/2) (by norm_num)
    (Or.inl (by norm_num)) (Or.inr ⟨by norm_num, h2⟩)
  have line := ProjectB.Impact.affine (Fintype.card (EvenNonce C)) n s h
    (Fact.out : n.Prime).two_le h2
  rw [line (1/2) (by norm_num) (by norm_num)] at he
  have hb := support_bound C A s h hq hh 1 zero_le_one
  have hx : strong C A = 1 := by linarith only [strong_le C A, hb, he]
  have hy : simulated C A = 1 - value (Fintype.card (EvenNonce C)) n s h 1 := by
    linarith only [he, hx]
  refine ⟨A, hq, hx, hy, ?_⟩
  intro w hw hw1
  rw [hx, hy, line w hw hw1]
  ring

#print axioms ProjectB.Manuscript.full_success
end ProjectB.Manuscript
