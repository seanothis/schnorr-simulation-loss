import Toy
import Best
/- Test the quantifiers in Proposition B and the plateau condition using
the submitted order-five model. The same chosen caller is reused. -/
open Taproot Taproot.BIP340Security ProjectB ProjectB.Sharp ProjectB.Impact Referee
open scoped ENNReal
namespace ProjectA.Check
noncomputable section

/-- The hypothesis of Proposition B has inhabitants for every signing
budget, already at signing budget zero. -/
theorem one_case : ∃ A : Caller tiny Bool, (∀ s, Bounded tiny A s 1) ∧
    strong tiny A = 1 ∧ simulated tiny A = 1 := by
  obtain ⟨A,hb,hx⟩ := realise tiny false true 0 1 (by rw [twoSlots]; decide) 0
    le_rfl (Or.inl zero_le_one) (Or.inl (by decide))
  have hs : strong tiny A = 1 := by simpa [value] using hx
  refine ⟨A, fun s pk => ?_, hs, single_hash_full tiny A 0 hb hs⟩
  exact ⟨(hb pk).1.mono (Nat.zero_le s), (hb pk).2⟩

private theorem coe_cert (A : Caller tiny Bool) (w : ℝ) :
    (certified tiny A 1 2 w).toReal =
    max (max (strong tiny A - value 2 5 1 2 1) 0)
      (max ((strong tiny A - value 2 5 1 2 w) / w) 0) := by
  change (max (base tiny A 1 2) _).toReal = _
  rw [base_real, ENNReal.toReal_max ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', twoSlots]

/-- It is the *score* that is invariant across weights in Theorem 9.
The two inputs below differ for one admissible caller. Thus monotonicity
alone cannot suffice for the general claim about arbitrary objectives. -/
theorem input_separation : ∃ A : Caller tiny Bool,
    Bounded tiny A 1 2 ∧ strong tiny A = 1/5 ∧
    (certified tiny A 1 2 1).toReal = 0 ∧
    (certified tiny A 1 2 5).toReal = 1/25 := by
  obtain ⟨A,hb,hx⟩ := realise tiny false true 0 0 (Nat.zero_le _) 0
    le_rfl (Or.inl zero_le_one) (Or.inl (by decide))
  have hs : strong tiny A = 1/5 := by simpa [value] using hx
  have hh : Bounded tiny A 1 2 := fun pk =>
    ⟨(hb pk).1.mono (by decide), (hb pk).2.mono (by decide)⟩
  refine ⟨A, hh, hs, ?_, ?_⟩ <;> rw [coe_cert, hs] <;> norm_num [value, max_def]

#print axioms one_case
#print axioms input_separation
end
end ProjectA.Check
