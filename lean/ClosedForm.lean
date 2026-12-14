import Occupancy

/-! Compare the terminal loss with TwoLabels.cost. After a matched hit,
one remaining mark is worth more as a terminal address than as another
chance of a mismatch. The initial one-mark case has no previous hit. -/
namespace ProjectB.TerminalLoss
noncomputable section

private lemma cost_rec (k n s u : ℕ) :
    (↑(TwoLabels.cost k n (s+1) u) : ℝ) =
    ↑(TwoLabels.cost k n s u) + (u:ℝ)/k *
      ((1 - 1/(n:ℝ) + ↑(TwoLabels.cost k n s (u-1))/n) - ↑(TwoLabels.cost k n s u)) := by
  rw [TwoLabels.cost]
  unfold TwoLabels.hitCost
  push_cast
  ring

private lemma cost_at_zero (k n s : ℕ) : TwoLabels.cost k n s 0 = 0 := by
  induction s with
  | zero => rfl
  | succ s ih => simp [TwoLabels.cost, ih]

private lemma all_hit_at_zero (k s : ℕ) : allHit k s 0 = 1 := by
  induction s with
  | zero => simp [allHit]
  | succ s ih => simp [allHit, ih]

theorem cost_one_hit (k n s : ℕ) (_hk : 0 < k) (_hn : 2 ≤ n) :
    (↑(TwoLabels.cost k n s 1) : ℝ) = credit n 1 * allHit k s 1 := by
  induction s with
  | zero => simp [TwoLabels.cost, allHit]
  | succ s ih =>
    rw [cost_rec, ih, allHit]
    simp only [Nat.sub_self, cost_at_zero, all_hit_at_zero, credit, Rat.cast_zero]
    ring

private lemma empty_loss (k n s : ℕ) (w : ℝ) :
    loss k n s 0 w = (1-w)*(1/(n:ℝ)) := by
  induction s with
  | zero => simp [loss, cap]
  | succ s ih => simp [loss, ih]

private lemma mix_le {b c p : ℝ} (h : b ≤ c) (hp : p ≤ 1) :
    b + p * (max b c - b) ≤ c := by
  rw [max_eq_right h]
  linarith [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h)]

/-- With one initial hash and no previous hit, the hit branch dominates. -/
private lemma one_initial (k n s : ℕ) (hk : 0 < k) (hn : 2 ≤ n) :
    loss k n s 1 1 ≤ loss k n s 0 (1/n) := by
  induction s with
  | zero =>
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h : (1:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr hn'
    rw [empty_loss, loss]
    simp only [sub_self, zero_mul]
    exact mul_nonneg (sub_nonneg.mpr h) (by positivity)
  | succ s ih =>
    refine le_trans ?_ (loss_step k n s 0 (1/n))
    rw [loss]
    exact mix_le ih ((div_le_one (by positivity)).mpr (by exact_mod_cast hk))

theorem loss_one (k n s : ℕ) (hk : 0 < k) (hn : 2 ≤ n) :
    loss k n s 1 1 = (↑(TwoLabels.cost k n s 1) : ℝ)/n := by
  induction s with
  | zero => simp [loss, TwoLabels.cost]
  | succ s ih =>
    rw [loss, cost_rec]
    rw [max_eq_right (one_initial k n s hk hn), ih, empty_loss, cost_at_zero]
    push_cast
    ring

/-- After a previous hit, one remaining mark is retained. -/
private lemma one_reserved (k n s : ℕ) (hn : 2 ≤ n) (w : ℝ)
    (hw : 0 ≤ w) (hmax : w ≤ 1/(n:ℝ)) : loss k n s 1 w = 1-w := by
  induction s with
  | zero => simp [loss, cap]
  | succ s ih =>
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have half : (1:ℝ)/n ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hit : (1-w/n) * (1/(n:ℝ)) ≤ 1-w := by
      have h := mul_le_mul_of_nonneg_right
        (show 1-w/n ≤ 1 by linarith [show 0 ≤ w/(n:ℝ) by positivity])
        (show 0 ≤ 1/(n:ℝ) by positivity)
      linarith
    rw [loss]
    rw [ih, empty_loss, max_eq_left hit, sub_self, mul_zero, add_zero]

private lemma prefer_hit (k n s u : ℕ) (hk : u ≤ k) (hn : 2 ≤ n)
    (hu : 2 ≤ u) (w : ℝ) (hw : 0 ≤ w) :
    loss k n s u w ≤ loss k n s (u-1) (w/n) := by
  induction s with
  | zero =>
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h : w/(n:ℝ) ≤ w := div_le_self hw hn'
    simp [loss, cap, show u ≠ 0 by omega, show u-1 ≠ 0 by omega]
    linarith
  | succ s ih =>
    refine le_trans ?_ (loss_step k n s (u-1) (w/n))
    rw [loss]
    have hk' : 0 < k := by omega
    exact mix_le ih ((div_le_one (by positivity)).mpr (by exact_mod_cast hk))

private lemma credit_prev (n u : ℕ) (hu : 2 ≤ u) :
    credit n u = credit n (u-1)/n := by
  rcases u with _ | (_ | u)
  · omega
  · omega
  · rw [credit]
    rfl

/-- The same formula extends to one mark provided a previous agreement
has already discounted the target by at least a factor of n. -/
private lemma paid (k n s u : ℕ) (hk : u ≤ k) (hn : 2 ≤ n) (hu : 1 ≤ u)
    (w : ℝ) (hw : 0 ≤ w) (h1 : w ≤ 1) (hprev : u = 1 → w ≤ 1/(n:ℝ)) :
    loss k n s u w =
      1-w + w*((↑(TwoLabels.cost k n s u) : ℝ) - credit n u * allHit k s u) := by
  induction s generalizing u w with
  | zero => simp [loss, cap, TwoLabels.cost, allHit, show u ≠ 0 by omega]
  | succ s ih =>
    by_cases h : u = 1
    · subst u
      rw [one_reserved k n (s+1) hn w hw (hprev rfl), cost_one_hit k n (s+1) hk hn]
      ring
    have hu' : 2 ≤ u := by omega
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hnext := ih (u-1) (by omega) (by omega) (w/n)
      (by positivity) ((div_le_self hw hn').trans h1)
      (fun _ => div_le_div_of_nonneg_right h1 (by positivity))
    have hstay := ih u hk hu w hw h1 hprev
    rw [loss, max_eq_right (prefer_hit k n s u hk hn hu' w hw), hnext, hstay,
      cost_rec, allHit, credit_prev n u hu']
    ring

theorem loss_many (k n s u : ℕ) (hk : u ≤ k) (hn : 2 ≤ n) (hu : 2 ≤ u) :
    loss k n s u 1 = (↑(TwoLabels.cost k n s u) : ℝ) - credit n u * allHit k s u := by
  simpa using paid k n s u hk hn (by omega) 1 (by norm_num) le_rfl (by omega)

end
end ProjectB.TerminalLoss
#print axioms ProjectB.TerminalLoss.cost_one_hit
#print axioms ProjectB.TerminalLoss.loss_one
#print axioms ProjectB.TerminalLoss.loss_many
