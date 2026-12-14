import ExactLoss

/-!
The refined bound charges each *distinct* address only until its first
signing query. The reduction can keep using a signing oracle and does not
need a simulator for this step.
-/
namespace TwoLabels

variable {M C K D R : Type} [DecidableEq M] [DecidableEq C] [DecidableEq R]
variable [Fintype K] [Nonempty K] [Fintype D] [Nonempty D]
variable (P : Protocol K C D R)

theorem adaptive_from {s h : ℕ} {x : Tree M C D R} (hx : Within x s h)
    (t : State M C D R) (ht : Sound P t)
    (U : Finset (Addr M C)) (hU : Covers t U)
    (u : ℕ) (hu : U.card + h ≤ u) (hk : u ≤ Fintype.card K) :
    run P false x t ≤ run P true x t + cost (Fintype.card K) (Fintype.card D) s u := by
  classical
  induction hx generalizing t U u with
  | @done a r s h =>
    exact (terminal P ht a r).trans (le_add_of_nonneg_right
      (cost_valid Fintype.card_pos Fintype.card_pos s u hk).1)
  | @ask a next s h hnext ih =>
    rw [run, run, ← draw_add]
    apply draw_mono
    intro e
    refine ih e _ (sound_hash P ht a e) _ (covers_ask hU a e) u ?_ hk
    have := Finset.card_insert_le a U
    omega
  | @sign m next s h hnext ih =>
    let f := fun (k : K) (e : D) =>
      run P false (next (P.com k) (P.reply k e))
        (recordSign t (m,P.com k) e (P.reply k e))
    let g := fun (k : K) (e : D) =>
      run P true (next (P.com k) (P.reply k e))
        (recordSign t (m,P.com k) e (P.reply k e))
    let b := cost (Fintype.card K) (Fintype.card D) s u
    let c := cost (Fintype.card K) (Fintype.card D) s (u-1)
    let w : ℚ := hitCost (Fintype.card D) c - b
    have hw : 0 ≤ w := sub_nonneg.mpr
      (cost_valid Fintype.card_pos Fintype.card_pos s u hk).2.1
    have hbase (k : K) (e : D) : f k e ≤ g k e + b := by
      refine ih _ _ _ (sound_sign P ht m k e) _ (covers_sign hU _ _ _) u ?_ hk
      have : (U.erase (m,P.com k)).card ≤ U.card := Finset.card_erase_le
      omega
    have hhit (k : K) (hp : pending t (m,P.com k)) (e : D) : f k e ≤ g k e + c := by
      refine ih _ _ _ (sound_sign P ht m k e) _ (covers_sign hU _ _ _) (u - 1) ?_ (by omega)
      have := Finset.card_erase_add_one (hU _ hp)
      omega
    let T := Finset.univ.filter fun k : K => pending t (m,P.com k)
    have hc : (T.card : ℚ) ≤ u := by
      have htc : T.card ≤ U.card := by
        apply Finset.card_le_card_of_injOn (fun k => (m,P.com k))
        · intro k ht'
          exact hU _ (Finset.mem_filter.mp ht').2
        · intro i _ j _ he
          exact P.inj (congrArg Prod.snd he)
      exact_mod_cast (show T.card ≤ u by omega)
    change avg (fun k : K => draw (visible t (m,P.com k)) (f k)) ≤
      avg (fun k : K => draw (t.S (m,P.com k)) (g k)) +
        cost (Fintype.card K) (Fintype.card D) (s+1) u
    calc
      _ ≤ avg (fun k : K => draw (t.S (m,P.com k)) (g k) +
             (b + if k ∈ T then w else 0)) := by
        apply avg_mono
        intro k
        have hc' := compare_step P t m k (f k) (g k) b c
          (fun _ => (run_bounds P false _ _).2) (fun _ => (run_bounds P true _ _).1)
          (hbase k) (hhit k)
        by_cases hp : pending t (m,P.com k)
        · have hs : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
          rw [ite_eq_left hs]
          unfold pending at hp
          rw [ite_eq_left hp] at hc'
          exact hc'
        · have hs : k ∉ T := fun hmem => hp (Finset.mem_filter.mp hmem).2
          rw [ite_eq_right hs]
          unfold pending at hp
          rw [ite_eq_right hp] at hc'
          exact hc'
      _ ≤ _ := by
        rw [avg_add, avg_extra, cost]
        exact add_le_add le_rfl (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (by positivity)) hw))

/-- The refined transfer, quantifying over the full adaptive tree. -/
theorem adaptive {x : Tree M C D R} {s h : ℕ} (hx : Within x s h)
    (hh : h ≤ Fintype.card K) :
    run P false x empty ≤ run P true x empty + cost (Fintype.card K) (Fintype.card D) s h :=
  adaptive_from P hx empty (by simp [Sound, empty]) ∅
    (by simp [Covers, pending, empty]) h (by simp) hh

#print axioms adaptive
end TwoLabels
