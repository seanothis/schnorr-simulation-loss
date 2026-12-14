/- The first h classification positions may include a fresh appended query if the
caller made fewer than h live draws. We only discard position h, counted from zero. -/
import ScorePlus
open Taproot Taproot.BIP340Security OracleSpec OracleComp FiatShamir MeasureTheory
open scoped ENNReal
namespace ProjectB.Early
open ProjectB.Sharp ProjectB.Impact
noncomputable section
variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]
local instance tailUniform : UniformAnswerMeasure (Unit →ₒ ZMod n) :=
  UniformAnswerMeasure.ofFiniteNonempty _

/-- Integrate a linear upper bound over any discrete probability law. -/
theorem merge {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (a b : ℝ≥0∞) (p q : α → ℝ≥0∞)
    (h : ∀ᵐ z ∂μ, a * p z ≤ 1 + b * q z) :
    a * (∫⁻ z, p z ∂μ) ≤ 1 + b * (∫⁻ z, q z ∂μ) := by
  have H := lintegral_mono_ae h
  rw [lintegral_const_mul a Measurable.of_discrete,
    lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
    lintegral_const_mul b Measurable.of_discrete] at H
  exact H

private theorem combine {ι α β : Type} {S : OracleSpec ι} [AnswerMeasure S]
    (a b : ℝ≥0∞) (u : OracleComp S α) (f : α → OracleComp S β)
    (p q : β → Prop) (h : ∀ z ∈ support u,
       a * Pr{let x ← f z}[p x] ≤ 1 + b * Pr{let x ← f z}[q x]) :
    a * Pr{let x ← u >>= f}[p x] ≤ 1 + b * Pr{let x ← u >>= f}[q x] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  exact merge a b _ _ (ae_evalDist_of_forall_mem_support u h)

private theorem atom (e : ZMod n) :
    Pr{let x ← Fork.wrappedChallengeQuery (ZMod n)}[x = e] = (n:ℝ≥0∞)⁻¹ := by
  rw [← (Fork.simulateQ_uniformImpl_evalDistEq (Fork.wrappedChallengeQuery (ZMod n))).prEvent_eq]
  simp [Fork.wrappedChallengeQuery, simulateQ_query, QueryImpl.add_apply_inr,
    SampleableType.prEvent_uniformSample_eq_singleton, ZMod.card]

private theorem guess (d : EvenNonce C) (c : X × X) (r : ZMod n) :
    Pr{let x ← Fork.wrappedChallengeQuery (ZMod n)}[
      (sigma C).verify (publicKey C d) c x r = true] ≤ (n:ℝ≥0∞)⁻¹ := by
  by_cases hx : ∃ e, (sigma C).verify (publicKey C d) c e r = true
  · obtain ⟨e,he⟩ := hx
    rw [← atom e]
    exact prEvent_mono _ _ _ (fun x hx => TerminalLoss.challenge_unique C d c r hx he)
  · push Not at hx
    simp [hx]

theorem last_slot (A : SignatureAlg.UnforgeableAdversary (inROM (sigma C) (keyGen C) M))
    (s h : ℕ) (hb : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h)
    (d : EvenNonce C) :
    let B := cmaToNmaAdv (sigma C) (keyGen C) M (simTranscript C) A
    let x := Fork.runTrace (sigma C) (keyGen C) M B (publicKey C d)
    let cl := Fork.forkPoint (X × X) (ZMod n) (ZMod n) M h
    (n:ℝ≥0∞) * Pr{let r ← x}[(cl r).isSome] ≤
      1 + ((n-1 : ℕ):ℝ≥0∞) * Pr{let r ← x}[(cl r).isSome ∧ cl r ≠ some (Fin.last h)] := by
  have bud := Stateful.nmaAdvFromCma_nmaHashQueryBound (sigma C) (keyGen C) M A
    (simTranscript C) s h hb (publicKey C d)
  simp only [Fork.runTrace, cmaToNmaAdv, Stateful.nmaAdvFromCmaWithFinalQuery,
    simulateQ_bind, StateT.run_bind, bind_assoc]
  apply combine
  rintro ⟨⟨⟨m,c,r⟩,adv⟩,cache,log⟩ hz
  have len : log.length ≤ h := by
    simpa using Fork.queryLog_length_le_of_nmaHashQueryBound M bud (∅, []) hz
  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    QueryImpl.add_apply_inr, id_map, simulateQ_pure, StateT.run_pure, pure_bind]
  cases hc : cache (m,c) with
  | some e =>
    rw [Fork.roImpl_run_some M _ _ _ e hc, pure_bind]
    let t : Fork.Trace (X × X) (ZMod n) (ZMod n) M :=
      ⟨(m,c,r),adv,cache,log,(sigma C).verify (publicKey C d) c e r⟩
    have ne : Fork.forkPoint (X × X) (ZMod n) (ZMod n) M h t ≠ some (Fin.last h) := by
      intro hx
      have hh := (List.getElem?_eq_some_iff.mp
        (Fork.forkPoint_getElem?_eq_some_target M hx)).choose
      exact (not_lt.mpr len) hh
    simp only [hc, prEvent_pure]
    dsimp only [t] at ne
    simp only [ne, ne_eq, not_false_eq_true, and_true]
    split
    · simp only [mul_one]
      exact le_of_eq (by rw [← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add,
        Nat.add_sub_of_le (Fact.out : n.Prime).one_le])
    · simp
  | none =>
    rw [Fork.roImpl_run_none M _ _ _ hc, bind_assoc]
    simp only [pure_bind, QueryCache.cacheQuery_self]
    simp only [bind_pure_comp, prEvent_map]
    refine le_trans ?_ (le_add_right le_rfl)
    have hbound := guess C d c r
    have hid : (n:ℝ≥0∞) * (n:ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by exact_mod_cast (Fact.out : n.Prime).ne_zero) (by finiteness)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le) hid.le
    refine le_trans ?_ hbound
    refine prEvent_mono _ _ _ ?_
    intro z hsome
    obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp hsome
    exact Fork.verified_of_forkPoint_eq_some M hi

#print axioms last_slot
end
end ProjectB.Early
