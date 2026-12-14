import Fixed
import FixedSign
import Terminal

/-! Direct induction over VCVio computations, without a finite-message
assumption or a bound on private random draws. U covers all pending addresses.
u also reserves space for the remaining h public queries. -/

open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB
open CacheReview
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

theorem adaptive_vcv (x : Prog M X n (Output M X n)) (s h : ℕ)
    (hq : FiatShamir.signHashQueryBound M x s h)
    (t : View M X n) (l : List (M × X × X))
    (ht : Sound (model C d id) t) (hl : Tracks t l)
    (U : Finset (M × X × X)) (hU : Covers t U)
    (u : ℕ) (hu : U.card + h ≤ u) (hk : u ≤ Fintype.card (EvenNonce C)) :
    win (leftGame C d x t) ≤ win (rightGame C d x t l) +
      (↑(cost (Fintype.card (EvenNonce C)) (Fintype.card (ZMod n)) s u) : ℝ) := by
  induction x using OracleComp.inductionOn generalizing s h t l U u with
  | pure z =>
    refine (terminal_win C d z t l ht).trans (le_add_of_nonneg_right ?_)
    exact_mod_cast (cost_valid Fintype.card_pos (Fintype.card_pos (α := ZMod n)) s u hk).1
  | query_bind i f ih =>
    simp only [FiatShamir.signHashQueryBound, isQueryBoundP_query_bind_iff] at hq
    rcases i with ((j|a)|m)
    · rw [left_unif, right_unif]
      apply mean_le_add
      intro v
      exact ih v s h ⟨hq.1.2 v, hq.2.2 v⟩ t l ht hl U hU u hu hk
    · have hpos : 0 < h := by simpa using hq.2.1
      rw [left_hash, right_hash C d a f t l hl]
      apply pick_le_add
      intro e
      refine ih e s (h-1) ⟨hq.1.2 e, hq.2.2 e⟩ _ _ (sound_hash _ ht a e)
        (hl.hash a e) _ (covers_ask hU a e) u ?_ hk
      have := Finset.card_insert_le a U
      omega
    · have spos : 0 < s := by simpa using hq.1.1
      cases s with
      | zero => omega
      | succ s =>
        rw [left_sign, right_sign]
        refine sign_step (model C d id) t m s u U hU (by omega) hk
          (fun k e => win (leftGame C d (f ((model C d id).com k,(model C d id).reply k e))
            (recordSign t (m,(model C d id).com k) e ((model C d id).reply k e))))
          (fun k e => win (rightGame C d (f ((model C d id).com k,(model C d id).reply k e))
            (recordSign t (m,(model C d id).com k) e ((model C d id).reply k e))
            ((m,(model C d id).com k)::l)))
          (fun _ _ => win_le_one _) (fun _ _ => win_nonneg _) ?_ ?_
        · intro k e
          refine ih _ s h ⟨hq.1.2 _, hq.2.2 _⟩ _ _ (sound_sign _ ht m k e)
            (hl.sign _ _ _) _ (covers_sign hU _ _ _) u ?_ hk
          have : (U.erase (m,(model C d id).com k)).card ≤ U.card := Finset.card_erase_le
          omega
        · intro k hp e
          refine ih _ s h ⟨hq.1.2 _, hq.2.2 _⟩ _ _ (sound_sign _ ht m k e)
            (hl.sign _ _ _) _ (covers_sign hU _ _ _) (u - 1) ?_ (by omega)
          have := Finset.card_erase_add_one (hU _ hp)
          omega

theorem fixed_transfer (x : Prog M X n (Output M X n)) (s h : ℕ)
    (hq : FiatShamir.signHashQueryBound M x s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    win (leftGame C d x empty) ≤ win (rightGame C d x empty []) +
      (↑(cost (Fintype.card (EvenNonce C)) n s h) : ℝ) := by
  simpa only [ZMod.card] using adaptive_vcv C d x s h hq empty []
    (by simp [Sound, empty]) CacheReview.init.1 ∅ (by simp [Covers, pending, empty]) h
    (by simp) hh

#print axioms adaptive_vcv
#print axioms fixed_transfer
end
end ProjectB
