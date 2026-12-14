import Toy

/- The four rows of Table 1, using the order-five model. The mixing
argument generalises the fixed 15-way draw in Project A's TableWitness.
We use just the submitted Revision 3 theory and the earlier toy model.
There is no assertion of equality in a replay bound. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp
open ProjectB ProjectB.Sharp ProjectB.TerminalLoss Referee

namespace ProjectB.Table
noncomputable section

def possible (s : ℕ) (x : ℝ) : Set ℝ :=
  {y | ∃ A : Caller tiny Bool, Bounded tiny A s 1 ∧
       strong tiny A = x ∧ simulated tiny A = y}

private theorem cap {s : ℕ} {x y : ℝ} (a : y ∈ possible s x)
    (w : ℝ) (hw : 0 ≤ w) : x - w*y ≤ value 2 5 s 1 w := by
  obtain ⟨A,hb,rfl,rfl⟩ := a
  simpa only [twoSlots] using
    support_bound tiny A s 1 hb (by rw [twoSlots]; decide) w hw

private theorem exposed (s : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    ∃ x y, y ∈ possible s x ∧ x - w*y = value 2 5 s 1 w := by
  obtain ⟨A,hb,eq⟩ := realise tiny false true s 1 (by rw [twoSlots]; decide) w hw
    (Or.inr (by rw [twoSlots])) (Or.inl (by decide))
  exact ⟨_,_,⟨A,hb,rfl,rfl⟩,by simpa only [twoSlots] using eq⟩

private theorem minimum {s : ℕ} {x y : ℝ} (a : y ∈ possible s x)
    (w : ℝ) (hw : 0 < w) (eq : x - w*y = value 2 5 s 1 w) :
    IsLeast (possible s x) y := by
  refine ⟨a,?_⟩
  intro z hz
  have h := cap hz w hw.le
  rw [← eq] at h
  exact le_of_mul_le_mul_left (by linarith only [h] : w*y ≤ w*z) hw

section
variable {k : ℕ} (U : Finset (Fin (k+1)))

private def mix (A B : Caller tiny Bool) : Caller tiny Bool where
  main pk :=
    liftM ((Spec Bool (ZMod 5 × ZMod 5) (ZMod 5) (ZMod 5)).query (.inl (.inl k))) >>=
      fun i : Fin (k+1) => if i ∈ U then A.main pk else B.main pk

private lemma budget_mix {s : ℕ} (A B : Caller tiny Bool) (a : Bounded tiny A s 1)
    (b : Bounded tiny B s 1) : Bounded tiny (mix U A B) s 1 := by
  intro pk
  have hb (i : Fin (k+1)) : FiatShamir.signHashQueryBound Bool
      (if i ∈ U then A.main pk else B.main pk) s 1 := by
    split
    · exact a pk
    · exact b pk
  simp only [mix, FiatShamir.signHashQueryBound, isQueryBoundP_query_bind_iff]
  exact ⟨⟨by simp,fun i => (hb i).1⟩, ⟨by simp,fun i => (hb i).2⟩⟩

private theorem average_mix {α β : Type} [Fintype α] [Nonempty α]
    (f : α → β → ℝ) (a b : α → β) :
    mean (fun d => mean (fun i : Fin (k+1) => f d (if i ∈ U then a d else b d))) =
      (U.card : ℝ)/(k+1) * mean (fun d => f d (a d)) +
        (1 - (U.card : ℝ)/(k+1)) * mean (fun d => f d (b d)) := by
  have p (d : α) : mean (fun i : Fin (k+1) => f d (if i ∈ U then a d else b d)) =
        (U.card : ℝ)/(k+1) * f d (a d) + (1 - (U.card : ℝ)/(k+1)) * f d (b d) := by
    rw [mean_cases U _ (f d (b d)) (f d (a d))
      (fun i hi => by rw [ite_eq_right hi]) (fun i hi => by rw [ite_eq_left hi]),
      Fintype.card_fin]
    push_cast
    ring
  rw [funext p, mean_add, mean_scale, mean_scale]

/-- A common private draw is part of the caller. Each game samples it
according to its own law. There is no sharing of hidden state. -/
theorem mixture {s : ℕ} {x y u v x' y' : ℝ}
    (a : y ∈ possible s x) (b : v ∈ possible s u)
    (hx : (U.card : ℝ)/(k+1) * x + (1 - (U.card : ℝ)/(k+1)) * u = x')
    (hy : (U.card : ℝ)/(k+1) * y + (1 - (U.card : ℝ)/(k+1)) * v = y') :
    y' ∈ possible s x' := by
  obtain ⟨A,ha,rfl,rfl⟩ := a
  obtain ⟨B,hb,rfl,rfl⟩ := b
  refine ⟨mix U A B,budget_mix U A B ha hb,?_,?_⟩
  · rw [← hx]
    simp only [strong, left_keys]
    change win _ = (U.card : ℝ)/(k+1) * win _ + (1 - (U.card : ℝ)/(k+1)) * win _
    simp only [win_uniform, mix, left_unif]
    exact average_mix U (fun d u => win (leftGame tiny d u TwoLabels.empty))
      (fun d => A.main (publicKey tiny d)) (fun d => B.main (publicKey tiny d))
  · rw [← hy]
    simp only [← ordinary_eq, right_keys]
    change win _ = (U.card : ℝ)/(k+1) * win _ + (1 - (U.card : ℝ)/(k+1)) * win _
    simp only [win_uniform, mix, right_unif]
    exact average_mix U (fun d u => win (rightGame tiny d u TwoLabels.empty []))
      (fun d => A.main (publicKey tiny d)) (fun d => B.main (publicKey tiny d))
end

private theorem top_pair (s : ℕ) : (1:ℝ) ∈ possible s 1 := by
  obtain ⟨A,hb,eq⟩ := realise tiny false true 0 1 (by rw [twoSlots]; decide) 0
    le_rfl (Or.inl zero_le_one) (Or.inl (by decide))
  have hs : strong tiny A = 1 := by simpa [value] using eq
  refine ⟨A, fun pk => ?_, hs, single_hash_full tiny A 0 hb hs⟩
  exact ⟨(hb pk).1.mono (Nat.zero_le s), (hb pk).2⟩

private theorem mid_one : (13/25:ℝ) ∈ possible 1 (3/5) := by
  obtain ⟨x,y,h,e⟩ := exposed 1 (9/10) (by norm_num)
  have p := cap h (5/6) (by norm_num)
  have q := cap h 1 zero_le_one
  norm_num [value, max_def] at e p q
  rwa [show x = 3/5 by linarith, show y = 13/25 by linarith] at h

private theorem mid_two : (7/25:ℝ) ∈ possible 2 (2/5) := by
  obtain ⟨x,y,h,e⟩ := exposed 2 (9/10) (by norm_num)
  have p := cap h (5/6) (by norm_num)
  have q := cap h 1 zero_le_one
  norm_num [value, max_def] at e p q
  rwa [show x = 2/5 by linarith, show y = 7/25 by linarith] at h

private theorem low_one : (1/50:ℝ) ∈ possible 1 (1/10) := by
  obtain ⟨x,y,h,e⟩ := exposed 1 2 (by norm_num)
  have p := cap h 1 zero_le_one
  have q := cap h 5 (by norm_num)
  norm_num [value, max_def] at e p q
  rwa [show x = 1/10 by linarith, show y = 1/50 by linarith] at h

theorem row_one : IsLeast (possible 1 (4/5)) (19/25) := by
  apply minimum _ (5/6) (by norm_num) (by norm_num [value,max_def])
  apply mixture ({0} : Finset (Fin 2)) (top_pair 1) mid_one <;> norm_num

theorem row_two : IsLeast (possible 2 (9/20)) (17/50) := by
  apply minimum _ (5/6) (by norm_num) (by norm_num [value,max_def])
  apply mixture ({0} : Finset (Fin 12)) (top_pair 2) mid_two <;> norm_num

theorem row_three : IsLeast (possible 2 (12/25)) (47/125) := by
  apply minimum _ (5/6) (by norm_num) (by norm_num [value,max_def])
  apply mixture ({0,1} : Finset (Fin 15)) (top_pair 2) mid_two <;>
    rw [show ({0,1} : Finset (Fin 15)).card = 2 from by decide] <;> norm_num

theorem row_four : IsLeast (possible 1 (1/2)) (21/50) := by
  apply minimum _ 1 zero_lt_one (by norm_num [value,max_def])
  apply mixture ({0} : Finset (Fin 5)) low_one mid_one <;> norm_num

#print axioms mixture
#print axioms row_one
#print axioms row_two
#print axioms row_three
#print axioms row_four
end
end ProjectB.Table
