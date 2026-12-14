import Best
import Strict

/-! A strict improvement in the one-hash model is possible.
Uses the abstract attainment theorem only. No efficiency conclusion. -/
open Taproot Taproot.BIP340Security
open scoped ENNReal
namespace ProjectB.Impact
open ProjectB.Sharp ProjectB.TerminalLoss
noncomputable section

private theorem score_lt_top (n : ℕ) (hn : 2 < n) (b : ℝ≥0∞) (hb : b < 1) :
    forkScore n 1 b < forkScore n 1 1 := by
  let c : ℝ≥0∞ := 1 / ((1:ℝ≥0∞)+1) - (n:ℝ≥0∞)⁻¹
  have hc : 0 < c := by
    apply tsub_pos_of_lt
    rw [one_div, ENNReal.inv_lt_inv]
    norm_num
    exact_mod_cast hn
  have hfin : c ≠ ⊤ := by
    exact ne_top_of_le_ne_top (by finiteness : 1 / ((1:ℝ≥0∞)+1) ≠ ⊤) tsub_le_self
  calc
    _ ≤ b*c := by unfold forkScore c; rw [Nat.cast_one]; gcongr
    _ < 1*c := ENNReal.mul_lt_mul_left hc.ne' hfin hb
    _ = _ := by simp [forkScore,c]

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

/-- At x=1 and s>0 the best one-hash weight strictly improves the fork bound. -/
theorem full_gain (A : Caller C M) (s : ℕ) (hs : 0 < s) (hn : 2 < n)
    (hx : strong C A = 1) :
    forkScore n 1 (base C A s 1) <
      forkScore n 1 (certified C A s 1 ((n:ℝ)/(n+1))) := by
  let k := Fintype.card (EvenNonce C)
  have hk : 0 < k := Fintype.card_pos
  have hp := (Fact.out : n.Prime).two_le
  have hl : 0 < value k n s 1 1 := by
    rw [value_eq_loss _ _ _ _ hp 1 zero_le_one le_rfl, loss_one k n s hk hp,
      cost_one_hit k n s hk hp]
    exact div_pos (mul_pos (credit_positive n 1 hp (by decide))
      ((allHit_positive k s 1 hk).mpr hs)) (by positivity)
  have hb : base C A s 1 < 1 := by
    rw [base_real, hx, ENNReal.ofReal_lt_one]
    exact sub_lt_self _ hl
  rw [one_exact, hx, sub_self, zero_div, sub_zero, ENNReal.ofReal_one, max_eq_right hb.le]
  exact score_lt_top n hn _ hb

/-- This case is attained in the specified query-only class. -/
theorem gain_exists [Nontrivial M] (s : ℕ) (hs : 0 < s) (hn : 2 < n) :
    ∃ A : Caller C M, Bounded C A s 1 ∧ strong C A = 1 ∧
      forkScore n 1 (base C A s 1) <
        forkScore n 1 (certified C A s 1 ((n:ℝ)/(n+1))) := by
  obtain ⟨m,z,hne⟩ := exists_pair_ne M
  obtain ⟨A,hq,ha⟩ := realise C m z s 1 Fintype.card_pos 0 le_rfl
    (Or.inl zero_le_one) (Or.inl hne)
  have hx : strong C A = 1 := by
    apply le_antisymm (strong_le C A)
    rw [zero_mul, sub_zero] at ha
    rw [ha]
    simpa using value_stop (Fintype.card (EvenNonce C)) n s 1 0
  exact ⟨A,hq,hx,full_gain C A s hs hn hx⟩

#print axioms full_gain
#print axioms gain_exists
end
end ProjectB.Impact
