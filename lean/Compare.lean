import ExactLoss

/-! The refined bound is never worse than the geometric estimate, which
is in turn bounded by the usual union bound. -/
namespace TwoLabels

variable (K D : Type) [Fintype K] [Nonempty K] [Fintype D] [Nonempty D]

theorem refined_le_geometric {q : ℕ} (hq : q ≤ Fintype.card K) (s u : ℕ) (hu : u ≤ q) :
    cost (Fintype.card K) (Fintype.card D) s u ≤ loss K D q s := by
  induction s generalizing u with
  | zero => simp [cost, loss]
  | succ s ih =>
    let k := Fintype.card K
    let d := Fintype.card D
    let a := cost k d s u
    let b := hitCost d (cost k d s (u-1))
    let l := loss K D q s
    have ha : a ≤ l := ih u hu
    have hb : b ≤ hitCost d l := hit_mono (ih _ (by omega))
    have hba : 0 ≤ b-a := sub_nonneg.mpr (cost_valid Fintype.card_pos
      Fintype.card_pos s u (hu.trans hq)).2.1
    have hq' : (q : ℚ) / k ≤ 1 := (div_le_one (size_pos K)).mpr (by exact_mod_cast hq)
    have hq0 : (0 : ℚ) ≤ (q : ℚ) / k := by positivity
    rw [cost, recurrence]
    calc
      _ ≤ a + (q : ℚ) / k * (b-a) :=
         add_le_add le_rfl (mul_le_mul_of_nonneg_right
           (div_le_div_of_nonneg_right (by exact_mod_cast hu) (by positivity)) hba)
      _ = (1 - (q : ℚ) / k) * a + (q : ℚ) / k * b := by ring
      _ ≤ (1 - (q : ℚ) / k) * l + (q : ℚ) / k * hitCost d l :=
        add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hq'))
          (mul_le_mul_of_nonneg_left hb hq0)
      _ = _ := by unfold hitCost l k d; ring

theorem geometric_le_union {q : ℕ} (hq : q ≤ Fintype.card K) (s : ℕ) :
    loss K D q s ≤ (s : ℚ) * q / Fintype.card K := by
  induction s with
  | zero => simp [loss]
  | succ s ih =>
    rw [recurrence, Nat.cast_succ]
    have h1 := sub_nonneg.mpr (loss_le K D hq s)
    have h2 := loss_nonneg K D hq s
    have h3 : (1 - loss K D q s) * (1 - 1 / Fintype.card D) ≤ 1 := by
      exact (mul_le_of_le_one_right h1 (sub_le_self _ (by positivity))).trans
        (sub_le_self _ h2)
    calc
      _ ≤ (s : ℚ) * q / Fintype.card K + (q : ℚ) / Fintype.card K * 1 :=
        add_le_add ih (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = _ := by ring

#print axioms refined_le_geometric
#print axioms geometric_le_union
end TwoLabels
