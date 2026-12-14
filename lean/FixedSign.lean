import Games

/-! Exact signing equations for the two fixed-key VCVio games.
The cache may contain arbitrary prior answers, including a pending hash of
the new commitment. The signing writer appends a result on both hits and misses. -/

open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB

open CacheReview
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)
    (m : M) (f : ((X × X) × ZMod n) → Prog M X n (Output M X n)) (t : View M X n)

theorem left_sign :
    win (leftGame C d (liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query (.inr m)) >>= f) t) =
      mean (fun k => pick (visible t (m,(model C d id).com k)) (fun e =>
        win (leftGame C d (f ((model C d id).com k,(model C d id).reply k e))
          (recordSign t (m,(model C d id).com k) e ((model C d id).reply k e))))) := by
  unfold leftGame
  rw [withLog_sign, exec_bind]
  refine (win_congr ((sign_rom C d m (source t)).bind_left _)).trans ?_
  simp only [bind_assoc, pure_bind]
  rw [win_uniform, mean]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [sign_source t _ ((model C d id).reply k), bind_map_left, win_answer]
  simp only [recordSign, logView_cons_rev]

theorem right_sign (l : List (M × X × X)) :
    win (rightGame C d (liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query (.inr m)) >>= f) t l) =
      mean (fun k => pick (t.S (m,(model C d id).com k)) (fun e =>
        win (rightGame C d (f ((model C d id).com k,(model C d id).reply k e))
          (recordSign t (m,(model C d id).com k) e ((model C d id).reply k e))
          ((m,(model C d id).com k)::l)))) := by
  unfold rightGame
  rw [routed_sign, withLog_sign, exec_bind]
  refine (win_congr ((sign_rom C d (true,m) (tagged t)).bind_left _)).trans ?_
  simp only [bind_assoc, pure_bind]
  rw [win_uniform, mean]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k _
  have hr := sign_labelled t (m,(model C d id).com k) ((model C d id).reply k)
  simp only [label] at hr
  rw [hr, bind_map_left, win_answer]
  simp only [recordSign, taggedLog_cons_rev]

#print axioms left_sign
#print axioms right_sign

end
end ProjectB
