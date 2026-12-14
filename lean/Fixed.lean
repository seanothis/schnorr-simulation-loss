import Games

/-! Exact laws for both games at a private draw or a public oracle query. -/
open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB
open CacheReview
noncomputable section

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

section privateDraw
variable (j : ℕ) (f : Fin (j+1) → Prog M X n (Output M X n)) (t : View M X n)

lemma left_unif :
    win (leftGame C d (liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query
      (.inl (.inl j))) >>= f) t) = mean (fun e => win (leftGame C d (f e) t)) := by
  unfold leftGame
  rw [withLog_ambient, exec_unif, win_query]
  rfl

lemma right_unif (l : List (M × X × X)) :
    win (rightGame C d (liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query
      (.inl (.inl j))) >>= f) t l) = mean (fun e => win (rightGame C d (f e) t l)) := by
  unfold rightGame
  rw [routed_unif, withLog_ambient, exec_unif, win_query]
  rfl
end privateDraw

section publicHash
variable (a : M × X × X) (f : ZMod n → Prog M X n (Output M X n)) (t : View M X n)

omit [Fact n.Prime] in
lemma recordHash_L (e : ZMod n) : (recordHash t a e).L = t.L := by
  unfold recordHash
  split <;> rfl

lemma left_hash :
    win (leftGame C d (liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query
      (.inl (.inr a))) >>= f) t) =
       pick (visible t a) (fun e => win (leftGame C d (f e) (recordHash t a e))) := by
  unfold leftGame
  rw [withLog_ambient, exec_hash, hash_source, bind_map_left, win_answer]
  simp only [recordHash_L]

lemma right_hash (l : List (M × X × X)) (hl : Tracks t l) :
    win (rightGame C d (liftM ((Spec M (X × X) (ZMod n) (ZMod n)).query
      (.inl (.inr a))) >>= f) t l) =
       pick (visible t a) (fun e => win (rightGame C d (f e) (recordHash t a e) l)) := by
  unfold rightGame
  rw [routed_hash, withLog_ambient, exec_hash, hash_labelled hl, bind_map_left, win_answer]
  simp only [recordHash_L]
end publicHash

#print axioms left_unif
#print axioms right_unif
#print axioms left_hash
#print axioms right_hash
end
end ProjectB
