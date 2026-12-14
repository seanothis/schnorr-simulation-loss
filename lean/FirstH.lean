import ScorePlus

/-!
Select all classifier labels except the final one when lower bounding the
actual contextual fork. Its selector and its replay are left unchanged.
The finite sum argument uses the guarded components of VCVio's ReplayFork.
-/

open OracleSpec OracleComp ENNReal Finset
open scoped OracleSpec.PrimitiveQuery
namespace ProjectB.Early

variable {ι : Type} {spec : OracleSpec ι} {α : Type}

/-- Aggregate the first slots in the actual replay using a restricted sum.
The selected mass may include a fresh appended query at a smaller index
when the caller leaves unused hash budget. -/
theorem first_slots [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    [OracleSpec.UniformAnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) [Fintype (spec.Range i)]
    (cf : α → Option (Fin (qb i + 1)))
    (hreach : PathCfReachable main qb i cf) (_hpos : 0 < qb i) :
    (let q := Pr{let x ← main}[(cf x).isSome ∧ cf x ≠ some (Fin.last (qb i))]
     q * (q / (qb i : ℝ≥0∞) - (Fintype.card (spec.Range i) : ℝ≥0∞)⁻¹)) ≤
      Pr{let r ← contextFork main qb i cf}[r.isSome] := by
  let z := Fin.last (qb i)
  let S := univ.erase z
  let p := fun s => Pr{let x ← main}[cf x = some s]
  let d : ℝ≥0∞ := Fintype.card (spec.Range i)
  let trim := fun x => if cf x = some z then none else cf x
  have hp : Pr{let x ← main}[(cf x).isSome ∧ cf x ≠ some z] = ∑ s ∈ S, p s := by
    calc
      _ = Pr{let x ← main}[(trim x).isSome] := by
        refine prEvent_congr _ _ _ (fun x => ?_)
        by_cases hx : cf x = some z <;> simp [trim, hx]
      _ = ∑ s, Pr{let x ← main}[trim x = some s] := prEvent_isSome_eq_sum _ _
      _ = _ := by
        rw [← sum_erase_add _ _ (mem_univ z)]
        have hz : Pr{let x ← main}[trim x = some z] = 0 := by
          refine prEvent_eq_zero_of_forall_not _ _ (fun x => ?_)
          by_cases hx : cf x = some z <;> simp [trim, hx]
        rw [hz, add_zero]
        refine sum_congr rfl fun s hs => prEvent_congr _ _ _ (fun x => ?_)
        have hne := (mem_erase.mp hs).1.symm
        by_cases hx : cf x = some z <;> simp [trim, hx, hne]
  have hcard : S.card = qb i := by simp [S]
  have hfin : (∑ s ∈ S, p s) ≠ ⊤ := by rw [← hp]; exact prEvent_ne_top _
  dsimp only
  rw [hp]
  calc
    _ ≤ ∑ s ∈ S, (p s ^ 2 - p s / d) := by
      have h := ENNReal.mul_tsub_inv_le_sum_sq_sub_div S p d hfin
      rwa [hcard] at h
    _ ≤ ∑ s ∈ S, Pr{let r ← guardedContextFork main qb i cf s}[r.isSome] :=
      sum_le_sum fun s _ => sq_sub_div_le_prEvent_guardedContextFork main qb i cf hreach s
    _ = ∑ s ∈ S, Pr{let r ← contextFork main qb i cf}[r.map (cf ∘ Prod.fst) = some (some s)] :=
      sum_congr rfl fun s _ =>
        prEvent_guardedContextFork_eq_contextFork_component main qb i cf s
    _ ≤ ∑ s, Pr{let r ← contextFork main qb i cf}[r.map (cf ∘ Prod.fst) = some (some s)] :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => bot_le)
    _ ≤ _ := sum_prEvent_option_map_eq_some_le_isSome _ _

#print axioms first_slots
end ProjectB.Early
