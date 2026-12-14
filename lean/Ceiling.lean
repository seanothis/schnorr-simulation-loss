import ScorePlus

open OracleSpec OracleComp ENNReal
open scoped OracleSpec.PrimitiveQuery
open scoped PFunctor

namespace ProjectB.Early

variable {ι : Type} {spec : OracleSpec ι} {α : Type}

/-- A dynamically selected fork requires a fresh answer different from
the one at the occurrence picked by the first execution. -/
theorem ceiling [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    [OracleSpec.UniformAnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) [Fintype (spec.Range i)]
    (cf : α → Option (Fin (qb i + 1))) :
    Pr{let r ← contextFork main qb i cf}[r.isSome] ≤
      1 - (Fintype.card (spec.Range i) : ℝ≥0∞)⁻¹ := by
  have hw : contextFork main qb i cf =
      (Option.map PFunctor.FreeM.Cursor.SelectedForkView.outputs) <$>
        contextForkWitness main qb i cf := rfl
  rw [hw, prEvent_map, contextForkWitness,
    PFunctor.FreeM.Cursor.filterMapLocateAndForkSelected_eq_filterMapLocateAndForkBy,
    PFunctor.FreeM.Cursor.filterMapLocateAndForkBy_eq_bind_complete]
  have raw {β γ : Type} (x : spec.toPFunctor.FreeM β) (f : β → spec.toPFunctor.FreeM γ)
      (p : γ → Prop) {ε : ℝ≥0∞}
      (a : ∀ t, Pr{let v ← ofFreeM (f t)}[p v] ≤ ε) :
      Pr{let v ← ofFreeM (PFunctor.FreeM.bind x f)}[p v] ≤ ε :=
    prEvent_bind_le_of_forall_le (ofFreeM x) (fun t => ofFreeM (f t)) p a
  refine raw _ _ _ fun path => ?_
  rcases hcf : cf (PFunctor.FreeM.output main path) with _ | s
  · simp
  dsimp only
  rcases hlocated : PFunctor.FreeM.Cursor.locateAt?
      (P := spec.toPFunctor) i main path s with _ | located
  · simp
  dsimp only
  rw [ofFreeM_map, prEvent_map]
  refine (prEvent_mono (Cursor.completeOccurrence located.occurrence) _
    (fun second => ¬ located.completion.answer = second.answer) fun second => ?_).trans ?_
  · intro hsuccess heq
    simp [acceptContextForkWitness, classifyForkView,
      PFunctor.FreeM.Cursor.ForkView.firstAnswer,
      PFunctor.FreeM.Cursor.ForkView.secondAnswer, heq] at hsuccess
  · rw [prEvent_not_eq_one_sub, prEvent_answer_completeOccurrence,
      prEvent_query_eq_card_div]
    simp [Finset.filter_eq]

#print axioms ceiling

end ProjectB.Early
