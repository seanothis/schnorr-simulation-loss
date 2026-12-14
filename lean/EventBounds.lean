import Sharp

/-! Testing the interpretation as an unrestricted supremum over events.
The second lemma is conditional on the probabilities of an event. No
operational correspondence to a transcript distribution is assumed proved. -/
namespace ProjectB.Audit
open ProjectB.Sharp

/-- A common-event bound for the unnormalised extension to weights below
one has to include the certain event. No additional measure axioms needed. -/
theorem subunit_obstruction {Ω : Type} (P Q : Set Ω → ℝ)
    (hp : P Set.univ = 1) (hq : Q Set.univ = 1)
    (k n s : ℕ) (hn : 1 < n) (w : ℝ) (hw : w < 1) :
    ¬ (∀ E, P E - w * Q E ≤ value k n s 0 w) := by
  intro h
  have he := h Set.univ
  rw [hp, hq, mul_one, value_empty, max_eq_left (sub_nonneg.mpr hw.le)] at he
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hl : (1:ℝ) / n < 1 := (div_lt_one (by linarith)).mpr hn'
  exact (not_lt_of_ge he) (mul_lt_of_lt_one_right (sub_pos.mpr hw) hl)

/-- For unit weight, even a single observable event with the stated
probabilities would rule out the proposed common-event upper bound. -/
theorem event_obstruction {Ω : Type} (P Q : Set Ω → ℝ)
    (k n : ℕ) (hk : 0 < k) (hn : 1 < n) (E : Set Ω)
    (hp : P E = 1/(k:ℝ)) (hq : Q E = 1/(k:ℝ) * (1/n)) :
    ¬ (∀ B, P B - Q B ≤ value k n 1 1 1) := by
  intro h
  have he := h E
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hl : (1:ℝ)/n < 1 := (div_lt_one (by linarith)).mpr hn'
  have hg : (0:ℝ) < 1 - 1/(n:ℝ) := sub_pos.mpr hl
  have hz : (0:ℝ) < (1 - 1/(n:ℝ))*(1/n) := by positivity
  have hv : value k n 1 1 1 = (1/(k:ℝ))*((1-1/n)*(1/n)) := by
    simp only [one_div] at hg hz
    simp [value, max_eq_left hg.le, max_eq_right hz.le]
  rw [hp, hq, hv] at he
  apply (not_lt_of_ge he)
  calc
    _ < (1/(k:ℝ))*(1-1/n) :=
      mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right hg hl) (by positivity)
    _ = _ := by ring

#print axioms subunit_obstruction
#print axioms event_obstruction
end ProjectB.Audit
