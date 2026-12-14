import Adaptive
import VCVio.CryptoFoundations.FiatShamir.Sigma

/-! The adaptive signing step for real probabilities.
The cover, recurrence, injectivity and one-time charge are those of
TwoLabels.adaptive_from. The continuation probabilities need not be rational. -/
namespace ProjectB

open TwoLabels
noncomputable section

def mean {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card I

def pick {D : Type} [Fintype D] (v : Option D) (f : D → ℝ) : ℝ :=
  match v with
  | none => mean f
  | some e => f e

section
variable {I : Type} [Fintype I]

lemma mean_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

lemma mean_add (f g : I → ℝ) :
    mean (fun i => f i + g i) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

variable [Nonempty I]

lemma mean_const (x : ℝ) : mean (fun _ : I => x) = x := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, nsmul_eq_mul, hn]

theorem mean_le_add (f g : I → ℝ) (b : ℝ) (h : ∀ e, f e ≤ g e + b) :
    mean f ≤ mean g + b := by
  have hr := mean_mono h
  rwa [mean_add, mean_const] at hr

theorem pick_le_add (v : Option I) (f g : I → ℝ) (b : ℝ) (h : ∀ e, f e ≤ g e + b) :
    pick v f ≤ pick v g + b := by
  cases v with
  | none => exact mean_le_add f g b h
  | some e => exact h e

private lemma mean_extra [DecidableEq I] (S : Finset I) (b x : ℝ) :
    mean (fun i : I => b + if i ∈ S then x else 0) =
      b + (S.card : ℝ) / Fintype.card I * x := by
  rw [mean_add, mean_const]
  unfold mean
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- Pair the source's known value with the one equal target answer. -/
private lemma match_bound (f g : I → ℝ) (e : I) (c : ℚ)
    (hf : f e ≤ 1) (hg : ∀ i, 0 ≤ g i) (h : f e ≤ g e + ↑c) :
    f e ≤ mean g + ↑(hitCost (Fintype.card I) c) := by
  have ht : g e ≤ ∑ i, g i :=
    Finset.single_le_sum (f := g) (fun i _ => hg i) (Finset.mem_univ e)
  have hd : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have ho : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hc := mul_nonneg (sub_nonneg.mpr ho) (sub_nonneg.mpr hf)
  unfold mean hitCost
  push_cast
  field_simp
  nlinarith
end

variable {M C K D R : Type} [Fintype K] [Nonempty K] [Fintype D] [Nonempty D]

/-- At most u commitments can hit pending addresses. The upper bound on the
hit continuation has exactly the same cost as in the rational recurrence. -/
theorem sign_step (P : Protocol K C D R) (t : State M C D R) (m : M)
    (s u : ℕ) (U : Finset (M × C)) (hU : Covers t U)
    (hu : U.card ≤ u) (hk : u ≤ Fintype.card K)
    (f g : K → D → ℝ) (hf : ∀ k e, f k e ≤ 1) (hg : ∀ k e, 0 ≤ g k e)
    (hbase : ∀ k e, f k e ≤ g k e + ↑(cost (Fintype.card K) (Fintype.card D) s u))
    (hhit : ∀ k, pending t (m,P.com k) → ∀ e,
      f k e ≤ g k e + ↑(cost (Fintype.card K) (Fintype.card D) s (u-1))) :
    mean (fun k => pick (visible t (m,P.com k)) (f k)) ≤
      mean (fun k => pick (t.S (m,P.com k)) (g k)) +
        ↑(cost (Fintype.card K) (Fintype.card D) (s+1) u) := by
  classical
  let b := cost (Fintype.card K) (Fintype.card D) s u
  let c := cost (Fintype.card K) (Fintype.card D) s (u-1)
  let w : ℝ := ↑(hitCost (Fintype.card D) c) - (b : ℝ)
  have hw : 0 ≤ w := by
    have le : b ≤ hitCost (Fintype.card D) c :=
      (cost_valid Fintype.card_pos Fintype.card_pos s u hk).2.1
    exact sub_nonneg.mpr (by exact_mod_cast le)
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
    _ ≤ mean (fun k => pick (t.S (m,P.com k)) (g k) +
             ((b : ℝ) + if k ∈ T then w else 0)) := by
      apply mean_mono
      intro k
      by_cases hp : pending t (m,P.com k)
      · have ht : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hp.2
        rw [ite_eq_left ht, show (b : ℝ) + w = ↑(hitCost (Fintype.card D) c) by
          unfold w; ring]
        simp only [visible, hp.1, Option.none_or, he, pick]
        exact match_bound (f k) (g k) e c (hf k e) (hg k) (hhit k hp e)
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
        exact pick_le_add _ _ _ _ (hbase k)
    _ ≤ _ := by
      rw [mean_add, mean_extra, cost]
      push_cast
      exact add_le_add le_rfl (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (by positivity)) hw))

#print axioms sign_step
end
end ProjectB
