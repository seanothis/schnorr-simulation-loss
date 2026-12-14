import Low

/- Independent check of the logical strength of Corollary 5.
   In particular this file does not import FullSuccess.
   It reuses the supplied upper bound, attainment theorem and affine identity. -/
open Taproot Taproot.BIP340Security ProjectB.Sharp

namespace Referee
variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

theorem interior_iff (A : Caller C M) (s h : ℕ) (hb : Bounded C A s h)
    (h2 : 2 ≤ h) (hh : h ≤ Fintype.card (EvenNonce C))
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    strong C A - t * simulated C A = value (Fintype.card (EvenNonce C)) n s h t ↔
      strong C A = 1 ∧ simulated C A = 1 - value (Fintype.card (EvenNonce C)) n s h 1 := by
  let L := value (Fintype.card (EvenNonce C)) n s h 1
  have hL : strong C A - simulated C A ≤ L := by
    simpa only [one_mul] using support_bound C A s h hb hh 1 zero_le_one
  have hx := strong_le C A
  rw [ProjectB.Impact.affine _ n s h (Fact.out : n.Prime).two_le h2 t ht.le ht1.le]
  change strong C A - t * simulated C A = 1 - t + t * L ↔
    strong C A = 1 ∧ simulated C A = 1 - L
  constructor
  · intro eq
    have u : 0 ≤ (1-t)*(1-strong C A) :=
      mul_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr hx)
    have v : 0 ≤ t*(L-(strong C A - simulated C A)) :=
      mul_nonneg ht.le (sub_nonneg.mpr hL)
    have hu : (1-t)*(1-strong C A) = 0 := by linarith only [u,v,eq]
    have hv : t*(L-(strong C A - simulated C A)) = 0 := by linarith only [u,v,eq]
    have x := (mul_eq_zero.mp hu).resolve_left (sub_pos.mpr ht1).ne'
    have g := (mul_eq_zero.mp hv).resolve_left ht.ne'
    constructor <;> linarith only [x,g]
  · rintro ⟨x,y⟩
    rw [x,y]
    ring

theorem simultaneous (m : M) (s h : ℕ) (h2 : 2 ≤ h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    ∃ A : Caller C M, Bounded C A s h ∧ strong C A = 1 ∧
      simulated C A = 1 - value (Fintype.card (EvenNonce C)) n s h 1 ∧
      ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
        strong C A - w * simulated C A =
          value (Fintype.card (EvenNonce C)) n s h w := by
  obtain ⟨A,hb,e⟩ := realise C m m s h hh (1/3) (by norm_num)
    (Or.inl (by norm_num)) (Or.inr ⟨by norm_num,h2⟩)
  obtain ⟨x,y⟩ := (interior_iff C A s h hb h2 hh (1/3) (by norm_num) (by norm_num)).mp e
  refine ⟨A,hb,x,y,?_⟩
  intro w hw hw'
  rw [x,y,ProjectB.Impact.affine _ n s h (Fact.out : n.Prime).two_le h2 w hw hw']
  ring

#print axioms Referee.interior_iff
#print axioms Referee.simultaneous
end Referee
