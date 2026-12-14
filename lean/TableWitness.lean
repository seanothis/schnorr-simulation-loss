import ToySupport
/- The manuscript's third scalar row, lifted to a single typed caller.
This only uses an abstract group of order five, no cost restriction and
existence theorems. No assertion about a real signature implementation. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp
open ProjectB ProjectB.Sharp ProjectB.TerminalLoss Referee

namespace ProjectA.Check
noncomputable section

private def high : Finset (Fin 15) := {0, 1}
private def mix (A B : Caller tiny Bool) : Caller tiny Bool where
  main pk :=
    liftM ((Spec Bool (ZMod 5 × ZMod 5) (ZMod 5) (ZMod 5)).query (.inl (.inl 14))) >>=
      fun i : Fin 15 => if i ∈ high then A.main pk else B.main pk

private lemma budget_mix (A B : Caller tiny Bool) (a : Bounded tiny A 2 1)
    (b : Bounded tiny B 2 1) : Bounded tiny (mix A B) 2 1 := by
  intro pk
  have hb (i : Fin 15) : FiatShamir.signHashQueryBound Bool
      (if i ∈ high then A.main pk else B.main pk) 2 1 := by
    split
    · exact a pk
    · exact b pk
  simp only [mix, FiatShamir.signHashQueryBound, isQueryBoundP_query_bind_iff]
  exact ⟨⟨by decide,fun i => (hb i).1⟩, ⟨by decide,fun i => (hb i).2⟩⟩

private theorem average_mix {α β : Type} [Fintype α] [Nonempty α]
    (f : α → β → ℝ) (a b : α → β) :
    mean (fun d => mean (fun i : Fin 15 => f d (if i ∈ high then a d else b d))) =
      (2/15) * mean (fun d => f d (a d)) + (13/15) * mean (fun d => f d (b d)) := by
  have p (d : α) : mean (fun i : Fin 15 => f d (if i ∈ high then a d else b d)) =
        2/15 * f d (a d) + 13/15 * f d (b d) := by
    rw [mean_cases high _ (f d (b d)) (f d (a d))
      (fun i hi => by rw [ite_eq_right hi]) (fun i hi => by rw [ite_eq_left hi]),
      show high.card = 2 from by decide, Fintype.card_fin]
    push_cast
    ring
  rw [funext p, mean_add, mean_scale, mean_scale]

private theorem mix_scores (A B : Caller tiny Bool) :
    strong tiny (mix A B) = 2/15 * strong tiny A + 13/15 * strong tiny B ∧
    simulated tiny (mix A B) = 2/15 * simulated tiny A + 13/15 * simulated tiny B := by
  constructor
  · simp only [strong, left_keys]
    change win _ = 2/15 * win _ + 13/15 * win _
    simp only [win_uniform, mix, left_unif]
    exact average_mix (fun d u => win (leftGame tiny d u TwoLabels.empty))
      (fun d => A.main (publicKey tiny d)) (fun d => B.main (publicKey tiny d))
  · simp only [← ordinary_eq, right_keys]
    change win _ = 2/15 * win _ + 13/15 * win _
    simp only [win_uniform, mix, right_unif]
    exact average_mix (fun d u => win (rightGame tiny d u TwoLabels.empty []))
      (fun d => A.main (publicKey tiny d)) (fun d => B.main (publicKey tiny d))

/-- The nontrivial vertex at h=1 is exposed by any interior weight
between 5/6 and 1. Its coordinates follow from the two endpoint bounds. -/
private theorem low_case :
    ∃ B : Caller tiny Bool, Bounded tiny B 2 1 ∧ strong tiny B = 2/5 ∧
      simulated tiny B = 7/25 := by
  have hh : 1 ≤ Fintype.card (EvenNonce tiny) := by rw [twoSlots]; decide
  obtain ⟨B,hb,he⟩ := realise tiny false true 2 1 hh (9/10) (by norm_num)
    (Or.inl (by norm_num)) (Or.inl (by decide))
  have a := support_bound tiny B 2 1 hb hh (5/6) (by norm_num)
  have b := support_bound tiny B 2 1 hb hh 1 zero_le_one
  norm_num [twoSlots, value, max_def] at he a b
  exact ⟨B,hb,by linarith only [he,a,b],by linarith only [he,a,b]⟩

/-- Attainment of both coordinates for the third row of Table 1,
including equality in the support bound at the pivot. -/
theorem row_three :
    ∃ A : Caller tiny Bool, Bounded tiny A 2 1 ∧ strong tiny A = 12/25 ∧
      simulated tiny A = 47/125 ∧
      strong tiny A - 5/6 * simulated tiny A = value 2 5 2 1 (5/6) := by
  obtain ⟨A,ha,hx,hy⟩ := one_case
  obtain ⟨B,hb,hu,hv⟩ := low_case
  obtain ⟨u,v⟩ := mix_scores A B
  refine ⟨mix A B,budget_mix A B (ha 2) hb,?_⟩
  norm_num [u,v,hx,hy,hu,hv,value,max_def]


/-- At the specified source probability the pivot line is attained and
it supports all other callers, so this is an actual minimum. -/
theorem row_three_minimum :
    IsLeast {y : ℝ | ∃ A : Caller tiny Bool, Bounded tiny A 2 1 ∧
        strong tiny A = 12/25 ∧ simulated tiny A = y} (47/125) := by
  obtain ⟨A,hb,hx,hy,he⟩ := row_three
  refine ⟨⟨A,hb,hx,hy⟩,?_⟩
  rintro _ ⟨B,hq,hu,rfl⟩
  have bound := support_bound tiny B 2 1 hq (by rw [twoSlots]; decide) (5/6) (by norm_num)
  rw [twoSlots, ← he, hx, hy, hu] at bound
  linarith only [bound]

#print axioms row_three_minimum
#print axioms row_three
end
end ProjectA.Check
