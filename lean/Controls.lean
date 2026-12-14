import Handoff

/-! Independent sanity checks. The score is a subscore of Project B's
labelled game. One signing request cannot lose any mass through a repeat. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.RepeatCost
open CacheReview
noncomputable section

private theorem mean_between {I : Type} [Fintype I] [Nonempty I]
    (f g : I → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ g i) :
    0 ≤ mean f ∧ mean f ≤ mean g := by
  constructor
  · rw [← mean_const (I := I) 0]
    exact mean_mono fun i => (hf i).1
  · exact mean_mono fun i => (hf i).2

private theorem pick_between {I : Type} [Fintype I] [Nonempty I] (v : Option I)
    (f g : I → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ g i) :
    0 ≤ pick v f ∧ pick v f ≤ pick v g := by
  cases v with
  | none => exact mean_between f g hf
  | some e => exact hf e

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

theorem subscore (x : Prog M X n (Output M X n)) (t : View M X n)
    (l : Addresses M X) (hl : Tracks t l) :
    0 ≤ clean C d x t l ∧ clean C d x t l ≤ win (rightGame C d x t l) := by
  induction x using OracleComp.inductionOn generalizing t l with
  | pure z => exact ⟨win_nonneg _,le_rfl⟩
  | query_bind i f ih =>
    rcases i with ((j|a)|m)
    · rw [right_unif]
      exact mean_between (I := Fin (j+1)) (fun v => clean C d (f v) t l) _
        (fun v => ih v _ _ hl)
    · rw [right_hash C d a f t l hl]
      exact pick_between (I := ZMod n) _ (fun e => clean C d (f e) (recordHash t a e) l)
        _ (fun e => ih e _ _ (hl.hash a e))
    · rw [right_sign]
      let a := fun k => (m,(model C d id).com k)
      let r := fun k e => (model C d id).reply k e
      let F := fun k e => win (rightGame C d (f ((a k).2,r k e))
        (recordSign t (a k) e (r k e)) (a k::l))
      let G := fun k e => clean C d (f ((a k).2,r k e))
        (recordSign t (a k) e (r k e)) (a k::l)
      let B := fun k => if (t.S (a k)).isSome then (0:ℝ) else mean (G k)
      refine mean_between B (fun k => pick (t.S (a k)) (F k)) ?_
      intro k
      unfold B
      cases he : t.S (a k) with
      | some e => exact ⟨le_rfl, win_nonneg _⟩
      | none =>
        exact mean_between (G k) (F k) (fun e => ih _ _ _ (hl.sign (a k) e (r k e)))

theorem one_signature (x : Prog M X n (Output M X n)) (h : ℕ)
    (hq : FiatShamir.signHashQueryBound M x 1 h) :
    clean C d x empty [] = win (rightGame C d x empty []) := by
  apply le_antisymm (subscore C d x empty [] CacheReview.init.1).2
  simpa [charge] using discard C d x 1 h hq empty [] CacheReview.init.1

omit [DecidableEq X] in
theorem zero_loss_one_sign_no_hash : refinedLoss C 1 0 = 0 := by
  simp [refinedLoss,cost]

omit [DecidableEq X] in
theorem price_le_ordinary (s h : ℕ) (hh : h ≤ Fintype.card (EvenNonce C)) :
    refinedLoss C s h ≤ (s : ℝ)*(s+h) / Fintype.card (EvenNonce C) := by
  have sm := (refined_le_geometric (EvenNonce C) (ZMod n) hh s h le_rfl).trans
    (geometric_le_union (EvenNonce C) (ZMod n) hh s)
  rw [ZMod.card] at sm
  have hc := (Rat.cast_le (K := ℝ)).mpr sm
  push_cast at hc
  refine (add_le_add hc le_rfl).trans ?_
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [show (0:ℝ) ≤ s by positivity]

end
end ProjectB.RepeatCost
#print axioms ProjectB.RepeatCost.subscore
#print axioms ProjectB.RepeatCost.one_signature
#print axioms ProjectB.RepeatCost.zero_loss_one_sign_no_hash
#print axioms ProjectB.RepeatCost.price_le_ordinary
