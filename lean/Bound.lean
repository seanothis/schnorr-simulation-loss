import TwoLabels

/-! The two-label bound for arbitrary adaptive trees, conditional on a fixed key. -/

namespace TwoLabels

variable {M C K D R : Type} [DecidableEq M] [DecidableEq C] [DecidableEq R]
variable [Fintype K] [Nonempty K] [Fintype D] [Nonempty D]
variable (P : Protocol K C D R)

omit [DecidableEq M] [DecidableEq C] [DecidableEq R] [Fintype K] [Nonempty K] in
/-- Compare the two signing branches, at a fixed sampled commitment. -/
lemma compare_one (t : State M C D R) (m : M) (k : K)
    (f g : D → ℚ) (b : ℚ) (hb : b ≤ 1) (hf : ∀ i, f i ≤ 1)
    (hg : ∀ i, 0 ≤ g i) (h : ∀ i, f i ≤ g i + b) :
    draw (visible t (m,P.com k)) f ≤ draw (t.S (m,P.com k)) g +
      (b + if (t.H (m,P.com k)).isSome then
        (1 - b) * (1 - 1 / Fintype.card D) else 0) := by
  have hn : (0 : ℚ) ≤ (1 - b) * (1 - 1 / Fintype.card D) :=
    mul_nonneg (sub_nonneg.mpr hb)
      (sub_nonneg.mpr ((div_le_one (size_pos D)).mpr (size_ge D)))
  unfold visible
  cases hs : t.S (m,P.com k) with
  | some e =>
    simp only [Option.some_or, draw]
    split <;> linarith [h e]
  | none =>
    cases hh : t.H (m,P.com k) with
    | some e => exact diagonal f g e b (hf e) hg (h e)
    | none =>
      simpa only [Option.none_or, Option.isSome_none, Bool.false_eq_true, ite_false, add_zero,
        draw_add] using draw_mono (none : Option D) h

/-- The state invariant charges one possible new address per further hash call. -/
theorem bound_from {Q s h : ℕ} (hQ : Q ≤ Fintype.card K)
    {x : Tree M C D R} (hx : Within x s h) (t : State M C D R) (ht : Sound P t)
    (hcap : ∀ m, min ((covered P t m).card + h) (Fintype.card K) ≤ Q) :
    run P false x t ≤ run P true x t + loss K D Q s := by
  classical
  induction hx generalizing t with
  | @done a r s h =>
    exact (terminal P ht a r).trans (le_add_of_nonneg_right (loss_nonneg K D hQ s))
  | @ask a next s h hnext ih =>
    rw [run, run, ← draw_add]
    apply draw_mono
    intro e
    apply ih e _ (sound_hash P ht a e)
    intro m
    have := hcap m
    have := covered_hash P t a e m
    omega
  | @sign m next s h hnext ih =>
    let f := fun (k : K) (e : D) =>
      run P false (next (P.com k) (P.reply k e))
        (recordSign t (m,P.com k) e (P.reply k e))
    let g := fun (k : K) (e : D) =>
      run P true (next (P.com k) (P.reply k e))
        (recordSign t (m,P.com k) e (P.reply k e))
    let b := loss K D Q s
    let w : ℚ := (1-b) * (1 - 1 / Fintype.card D)
    have hw : 0 ≤ w := mul_nonneg (sub_nonneg.mpr (loss_le K D hQ s))
      (sub_nonneg.mpr ((div_le_one (size_pos D)).mpr (size_ge D)))
    have hh (k : K) (e : D) : f k e ≤ g k e + b :=
      ih _ _ _ (sound_sign P ht m k e) hcap
    have hc : ((covered P t m).card : ℚ) ≤ Q := by
      exact_mod_cast (show (covered P t m).card ≤ Q by
        have := hcap m
        have := Finset.card_le_univ (covered P t m)
        omega)
    change avg (fun k : K => draw (visible t (m,P.com k)) (f k)) ≤
      avg (fun k : K => draw (t.S (m,P.com k)) (g k)) + loss K D Q (s + 1)
    calc
      _ ≤ avg (fun k : K => draw (t.S (m,P.com k)) (g k) +
             (b + if k ∈ covered P t m then w else 0)) := by
        apply avg_mono
        intro k
        simpa only [covered, Finset.mem_filter, Finset.mem_univ, true_and, w] using
          compare_one P t m k (f k) (g k) b (loss_le K D hQ s)
            (fun _ => (run_bounds P false _ _).2) (fun _ => (run_bounds P true _ _).1) (hh k)
      _ ≤ _ := by
        rw [avg_add, avg_extra, recurrence]
        exact add_le_add le_rfl (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (by positivity)) hw))

/-- The main finite-game bound. The cap Q = min(h, |K|) covers large budgets. -/
theorem two_labels {x : Tree M C D R} {s h : ℕ} (hx : Within x s h) :
    run P false x empty ≤ run P true x empty + loss K D (min h (Fintype.card K)) s := by
  exact bound_from P (min_le_right _ _) hx empty (by simp [Sound, empty])
    (by intro m; simp [covered, empty])

#print axioms two_labels
end TwoLabels
