import EmptyReserve
import WeightedStep

/-!
Strengthened adaptive transfer. Adapted from Project B AdaptiveVCV.lean.
The left and right games, routing, logs and budget semantics are unchanged.
-/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.TerminalLoss
open CacheReview
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

private lemma split_payoff {x y v b w : ℝ} (h : x ≤ y) (hx : x ≤ v)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hv : (1 - w) * v ≤ b) : x ≤ w * y + b :=
  calc
    x = w * x + (1 - w) * x := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h hw)
      ((mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hw')).trans hv)

theorem weighted_vcv (x : Prog M X n (Output M X n)) (s h : ℕ)
    (hq : FiatShamir.signHashQueryBound M x s h)
    (t : View M X n) (l : List (M × X × X))
    (ht : Sound (model C d id) t) (hl : Tracks t l)
    (U : Finset (M × X × X)) (hU : Covers t U)
    (u : ℕ) (hu : U.card + h ≤ u) (hk : u ≤ Fintype.card (EvenNonce C)) :
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
    win (leftGame C d x t) ≤ w * win (rightGame C d x t l) +
      loss (Fintype.card (EvenNonce C)) (Fintype.card (ZMod n)) s u w := by
  induction x using OracleComp.inductionOn generalizing s h t l U u with
  | pure z =>
    intro w hw hw'
    apply split_payoff (terminal_win C d z t l ht) _ hw hw' (initial_le _ _ _ _ _)
    by_cases hz : u = 0
    · have he : U = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [cap, ite_eq_left hz, ZMod.card]
      exact empty_reserve C d z t ht (fun a ha => by simpa [he] using hU a ha)
    · rw [cap, ite_eq_right hz]
      exact win_le_one _
  | query_bind i f ih =>
    intro w hw hw'
    simp only [FiatShamir.signHashQueryBound, isQueryBoundP_query_bind_iff] at hq
    rcases i with ((j|a)|m)
    · rw [left_unif, right_unif]
      apply mean_weighted
      intro v
      exact ih v s h ⟨hq.1.2 v, hq.2.2 v⟩ t l ht hl U hU u hu hk w hw hw'
    · have hpos : 0 < h := by simpa using hq.2.1
      rw [left_hash, right_hash C d a f t l hl]
      apply pick_weighted
      intro e
      refine ih e s (h-1) ⟨hq.1.2 e, hq.2.2 e⟩ _ _ (sound_hash _ ht a e)
        (hl.hash a e) _ (covers_ask hU a e) u ?_ hk w hw hw'
      have := Finset.card_insert_le a U
      omega
    · have spos : 0 < s := by simpa using hq.1.1
      cases s with
      | zero => omega
      | succ s =>
        rw [left_sign, right_sign, loss]
        refine weighted_sign (model C d id) t m u U hU (by omega) w _ _ hw
          (fun k e => win (leftGame C d (f ((model C d id).com k,(model C d id).reply k e))
            (recordSign t (m,(model C d id).com k) e ((model C d id).reply k e))))
          (fun k e => win (rightGame C d (f ((model C d id).com k,(model C d id).reply k e))
            (recordSign t (m,(model C d id).com k) e ((model C d id).reply k e))
            ((m,(model C d id).com k)::l)))
          (fun _ _ => win_nonneg _) ?_ ?_
        · intro k e
          refine ih _ s h ⟨hq.1.2 _, hq.2.2 _⟩ _ _ (sound_sign _ ht m k e)
            (hl.sign _ _ _) _ (covers_sign hU _ _ _) u ?_ hk w hw hw'
          have : (U.erase (m,(model C d id).com k)).card ≤ U.card := Finset.card_erase_le
          omega
        · intro k hp e
          refine ih _ s h ⟨hq.1.2 _, hq.2.2 _⟩ _ _ (sound_sign _ ht m k e)
            (hl.sign _ _ _) _ (covers_sign hU _ _ _) (u - 1) ?_ (by omega)
            _ (by positivity) ?_
          · have := Finset.card_erase_add_one (hU _ hp)
            omega
          · have hD : (1:ℝ) ≤ Fintype.card (ZMod n) := by
              exact_mod_cast Fintype.card_pos
            exact (div_le_one (by positivity)).mpr (hw'.trans hD)

theorem fixed_win (x : Prog M X n (Output M X n)) (s h : ℕ)
    (hq : FiatShamir.signHashQueryBound M x s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    win (leftGame C d x empty) ≤ win (rightGame C d x empty []) +
      loss (Fintype.card (EvenNonce C)) n s h 1 := by
  simpa only [ZMod.card, one_mul] using weighted_vcv C d x s h hq empty []
    (by simp [Sound, empty]) CacheReview.init.1 ∅ (by simp [Covers, pending, empty]) h
    (by simp) hh 1 zero_le_one le_rfl

#print axioms weighted_vcv
#print axioms fixed_win
end
end ProjectB.TerminalLoss
