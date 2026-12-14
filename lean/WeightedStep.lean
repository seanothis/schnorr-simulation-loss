import Envelope

/-!
Project B's Step.sign_step counts pending addresses. The comparison below
keeps the coefficient of the target score as an argument. Matching one
known source challenge against a fresh uniform target challenge divides
that coefficient by the challenge count. There is no charge for a mismatch
until the terminal payoff is bounded. Counting adapted from Step.lean.
-/
namespace ProjectB.TerminalLoss
open TwoLabels
noncomputable section

section
variable {I : Type} [Fintype I] [Nonempty I]

omit [Nonempty I] in
lemma mean_scale (w : ℝ) (g : I → ℝ) :
    mean (fun i => w * g i) = w * mean g := by
  simp only [mean, ← Finset.mul_sum, mul_div_assoc]

lemma mean_weighted (f g : I → ℝ) (w b : ℝ) (h : ∀ i, f i ≤ w * g i + b) :
    mean f ≤ w * mean g + b := by
  rw [← mean_scale]
  exact mean_le_add _ _ _ h

lemma pick_weighted (v : Option I) (f g : I → ℝ) (w b : ℝ)
    (h : ∀ i, f i ≤ w * g i + b) : pick v f ≤ w * pick v g + b := by
  cases v with
  | none => exact mean_weighted _ _ _ _ h
  | some e => exact h e

private lemma mean_extra [DecidableEq I] (S : Finset I) (b x : ℝ) :
    mean (fun i : I => b + if i ∈ S then x else 0) =
      b + (S.card : ℝ) / Fintype.card I * x := by
  rw [mean_add, mean_const]
  unfold mean
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  ring

omit [Nonempty I] in
theorem one_term (g : I → ℝ) (e : I) (w : ℝ) (hw : 0 ≤ w) (hg : ∀ i, 0 ≤ g i) :
    (w / Fintype.card I) * g e ≤ w * mean g := by
  have ht : g e ≤ ∑ i, g i :=
    Finset.single_le_sum (f := g) (fun i _ => hg i) (Finset.mem_univ e)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht (by positivity)) hw
end

variable {M C K D R : Type} [Fintype K] [Nonempty K] [Fintype D] [Nonempty D]

theorem weighted_sign (P : Protocol K C D R) (t : State M C D R) (m : M)
    (u : ℕ) (U : Finset (M × C)) (hU : Covers t U) (hu : U.card ≤ u)
    (w b c : ℝ) (hw : 0 ≤ w)
    (f g : K → D → ℝ) (hg : ∀ k e, 0 ≤ g k e)
    (hbase : ∀ k e, f k e ≤ w * g k e + b)
    (hhit : ∀ k, pending t (m,P.com k) → ∀ e,
      f k e ≤ (w / Fintype.card D) * g k e + c) :
    mean (fun k => pick (visible t (m,P.com k)) (f k)) ≤
      w * mean (fun k => pick (t.S (m,P.com k)) (g k)) +
        (b + (u:ℝ) / Fintype.card K * (max b c - b)) := by
  classical
  let x := max b c - b
  have hx : 0 ≤ x := sub_nonneg.mpr (le_max_left _ _)
  let T := Finset.univ.filter fun k : K => pending t (m,P.com k)
  have hc : (T.card : ℝ) ≤ u := by
    have htc : T.card ≤ U.card := by
      apply Finset.card_le_card_of_injOn (fun k => (m,P.com k))
      · intro k ht'
        exact hU _ (Finset.mem_filter.mp ht').2
      · intro i _ j _ he
        exact P.inj (congrArg Prod.snd he)
    exact_mod_cast htc.trans hu
  calc
    _ ≤ mean (fun k => w * pick (t.S (m,P.com k)) (g k) +
             (b + if k ∈ T then x else 0)) := by
      apply mean_mono
      intro k
      by_cases hp : pending t (m,P.com k)
      · have ht : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hp.2
        rw [ite_eq_left ht, show b + x = max b c by unfold x; ring]
        simp only [visible, hp.1, Option.none_or, he, pick]
        exact (hhit k hp e).trans
          (add_le_add (one_term _ e w hw (hg k)) (le_max_right b c))
      · have ht : k ∉ T := fun ht => hp (Finset.mem_filter.mp ht).2
        have eq : visible t (m,P.com k) = t.S (m,P.com k) := by
          unfold visible
          cases hs : t.S (m,P.com k) with
          | some e => rfl
          | none =>
            cases hh : t.H (m,P.com k) with
            | none => rfl
            | some e => exact (hp ⟨hs, by simp [hh]⟩).elim
        rw [ite_eq_right ht, add_zero, eq]
        exact pick_weighted _ _ _ _ _ (hbase k)
    _ ≤ _ := by
      rw [mean_add, mean_scale, mean_extra]
      exact add_le_add le_rfl (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (by positivity)) hx))

#print axioms mean_weighted
#print axioms pick_weighted
#print axioms one_term
#print axioms weighted_sign
end
end ProjectB.TerminalLoss
