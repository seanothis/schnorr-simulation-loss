import Transfer
import Compare

/-! Independent review of the loss in Project B.
This module works before the reduction's simulator. It does not identify
the auxiliary score with the simulated VCVio game. -/

open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB.RepeatCost
open CacheReview
noncomputable section

/-- With i previous signatures, each further signature can repeat at
most one of the previously signed addresses. -/
def charge (K i : ℕ) : ℕ → ℝ
  | 0 => 0
  | s+1 => (i : ℝ) / K + charge K (i+1) s

theorem charge_nonneg (K i s : ℕ) : 0 ≤ charge K i s := by
  induction s generalizing i with
  | zero => simp [charge]
  | succ s ih => exact add_nonneg (by positivity) (ih _)

theorem charge_eq (K i s : ℕ) :
    charge K i s = ((s : ℝ)*i + s*(s-1 : ℝ)/2) / K := by
  induction s generalizing i with
  | zero => simp [charge]
  | succ s ih => rw [charge, ih]; push_cast; ring

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

abbrev Addresses (M X : Type) := List (M × X × X)

/-- Score the labelled game at its normal final decision. When a signing
query repeats an exact address, assign zero to the entire continuation.
The adversary itself and its budgets have not been changed. -/
def clean (x : Prog M X n (Output M X n)) : View M X n → Addresses M X → ℝ :=
  OracleComp.construct (C := fun _ => View M X n → Addresses M X → ℝ)
    (fun z t l => win (rightGame C d (pure z) t l))
    (fun i _ recurs => by
      rcases i with ((j|a)|m)
      · exact fun t l => mean (fun v : Fin (j+1) => recurs v t l)
      · exact fun t l => pick (visible t a) (fun e => recurs e (recordHash t a e) l)
      · exact fun t l => mean (fun k : EvenNonce C =>
          let a := (m,(model C d id).com k)
          if (t.S a).isSome then (0 : ℝ)
          else mean (fun e : ZMod n =>
            let r := (model C d id).reply k e
            recurs (a.2,r) (recordSign t a e r) (a::l)))) x

/-- Any previous unsigned hash is immaterial to the label-true hit test. -/
theorem hit_count (t : View M X n) (l : Addresses M X) (hl : Tracks t l) (m : M) :
    (Finset.univ.filter fun k : EvenNonce C => (t.S (m,(model C d id).com k)).isSome).card
      ≤ l.length := by
  have hc : (Finset.univ.filter fun k : EvenNonce C =>
      (t.S (m,(model C d id).com k)).isSome).card ≤ l.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun k => (m,(model C d id).com k))
    · intro k hk
      exact List.mem_toFinset.mpr ((hl _).mpr (Finset.mem_filter.mp hk).2)
    · intro i _ j _ he
      exact (model C d id).inj (congrArg Prod.snd he)
  exact hc.trans (List.toFinset_card_le _)

/-- Bound the price of assigning zero to repeated signing addresses. -/
theorem discard (x : Prog M X n (Output M X n)) (s h : ℕ)
    (hq : FiatShamir.signHashQueryBound M x s h)
    (t : View M X n) (l : Addresses M X) (hl : Tracks t l) :
    win (rightGame C d x t l) ≤ clean C d x t l +
      charge (Fintype.card (EvenNonce C)) l.length s := by
  induction x using OracleComp.inductionOn generalizing s h t l with
  | pure z => exact le_add_of_nonneg_right (charge_nonneg _ _ _)
  | query_bind i f ih =>
    simp only [FiatShamir.signHashQueryBound, isQueryBoundP_query_bind_iff] at hq
    rcases i with ((j|a)|m)
    · rw [right_unif]
      exact mean_le_add (I := Fin (j+1)) _ (fun v => clean C d (f v) t l) _ (fun v =>
        ih v s h ⟨hq.1.2 v, hq.2.2 v⟩ t l hl)
    · rw [right_hash C d a f t l hl]
      exact pick_le_add (I := ZMod n) _ _ (fun e => clean C d (f e) (recordHash t a e) l) _ (fun e =>
        ih e s (h-1) ⟨hq.1.2 e, hq.2.2 e⟩ _ _ (hl.hash a e))
    · have hpos : 0 < s := by simpa using hq.1.1
      cases s with
      | zero => omega
      | succ s =>
        rw [right_sign, charge]
        let K := Fintype.card (EvenNonce C)
        let a := fun k => (m,(model C d id).com k)
        let r := fun k e => (model C d id).reply k e
        let pay := charge K (l.length+1) s
        let F := fun k e => win (rightGame C d (f ((a k).2,r k e))
          (recordSign t (a k) e (r k e)) (a k::l))
        let G := fun k e => clean C d (f ((a k).2,r k e))
          (recordSign t (a k) e (r k e)) (a k::l)
        let B := fun k => if (t.S (a k)).isSome then (0:ℝ) else mean (G k)
        let I := fun k => if (t.S (a k)).isSome then (1:ℝ) else 0
        have step (k : EvenNonce C) :
            pick (t.S (a k)) (F k) ≤ B k + I k + pay := by
          unfold B I
          cases he : t.S (a k) with
          | some e =>
            simp only [pick, Option.isSome_some, ite_true, zero_add]
            exact (win_le_one _).trans (le_add_of_nonneg_right (charge_nonneg _ _ _))
          | none =>
            simp only [pick, Option.isSome_none, Bool.false_eq_true, ite_false, add_zero]
            apply mean_le_add
            intro e
            exact ih _ s h ⟨hq.1.2 _, hq.2.2 _⟩ _ _ (hl.sign (a k) e (r k e))
        have tiny : mean I ≤ (l.length : ℝ) / K := by
          unfold mean I
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hit_count C d t l hl m) (by positivity)
        have bound := mean_le_add (fun k => pick (t.S (a k)) (F k))
          (fun k => B k + I k) pay step
        rw [mean_add, add_assoc] at bound
        exact bound.trans (add_le_add le_rfl (add_le_add tiny le_rfl))

/-- Retain Project B’s sharper adaptive charge as well. -/
theorem refined (x : Prog M X n (Output M X n)) (s h : ℕ)
    (hq : FiatShamir.signHashQueryBound M x s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    win (leftGame C d x empty) ≤ clean C d x empty [] +
      ((↑(cost (Fintype.card (EvenNonce C)) n s h) : ℝ) +
      (s : ℝ)*(s-1 : ℝ)/2 / Fintype.card (EvenNonce C)) := by
  have original := fixed_transfer C d x s h hq hh
  have price := discard C d x s h hq empty [] CacheReview.init.1
  rw [charge_eq] at price
  simp only [List.length_nil, Nat.cast_zero, mul_zero, zero_add] at price
  refine original.trans ((add_le_add price le_rfl).trans ?_)
  exact le_of_eq (by ring)

theorem combined (x : Prog M X n (Output M X n)) (s h : ℕ)
    (hq : FiatShamir.signHashQueryBound M x s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    win (leftGame C d x empty) ≤ clean C d x empty [] +
      (((s : ℝ)*h + s*(s-1 : ℝ)/2) / Fintype.card (EvenNonce C)) := by
  have original := fixed_transfer C d x s h hq hh
  have price := discard C d x s h hq empty [] CacheReview.init.1
  have small := (refined_le_geometric (EvenNonce C) (ZMod n) hh s h le_rfl).trans
    (geometric_le_union (EvenNonce C) (ZMod n) hh s)
  rw [ZMod.card] at small
  have sm : (↑(cost (Fintype.card (EvenNonce C)) n s h) : ℝ) ≤
      (s : ℝ) * h / Fintype.card (EvenNonce C) := by
    have hc := (Rat.cast_le (K := ℝ)).mpr small
    push_cast at hc
    exact hc
  rw [charge_eq] at price
  simp only [List.length_nil, Nat.cast_zero, mul_zero, zero_add] at price
  refine original.trans ((add_le_add price sm).trans ?_)
  exact le_of_eq (by ring)

/-- Average over the actual key distribution. This ends at clean, not at
the simulator or the existing fork theorem. -/
theorem averaged_refined (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) (s h : ℕ)
    (hq : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    (SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A).toReal ≤
       mean (fun k : EvenNonce C => clean C k (A.main (publicKey C k)) empty []) +
         ((↑(cost (Fintype.card (EvenNonce C)) n s h) : ℝ) +
          (s : ℝ)*(s-1 : ℝ)/2 / Fintype.card (EvenNonce C)) := by
  rw [left_keys]
  change win _ ≤ _
  rw [win_uniform]
  exact mean_le_add _ _ _ (fun k => refined C k _ s h (hq (publicKey C k)) hh)

theorem averaged (A : SignatureAlg.StrongUnforgeableAdversary (scheme C M)) (s h : ℕ)
    (hq : ∀ pk, FiatShamir.signHashQueryBound M (A.main pk) s h)
    (hh : h ≤ Fintype.card (EvenNonce C)) :
    (SignatureAlg.strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := X × X) (Chal := ZMod n) M) A).toReal ≤
       mean (fun k : EvenNonce C => clean C k (A.main (publicKey C k)) empty []) +
         (((s : ℝ)*h + s*(s-1 : ℝ)/2) / Fintype.card (EvenNonce C)) := by
  rw [left_keys]
  change win _ ≤ _
  rw [win_uniform]
  exact mean_le_add _ _ _ (fun k => combined C k _ s h (hq (publicKey C k)) hh)

end
end ProjectB.RepeatCost
#print axioms ProjectB.RepeatCost.discard
#print axioms ProjectB.RepeatCost.averaged_refined
#print axioms ProjectB.RepeatCost.averaged
