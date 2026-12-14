import Routes
import Sign
import Writer
import Prob
import Step

open Taproot Taproot.BIP340Security OracleSpec OracleComp TwoLabels
namespace ProjectB

open CacheReview
noncomputable section

abbrev Prog (M X : Type) (n : ℕ) := OracleComp (Spec M (X × X) (ZMod n) (ZMod n))
abbrev View (M X : Type) (n : ℕ) := TwoLabels.State M (X × X) (ZMod n) (ZMod n)
abbrev Output (M X : Type) (n : ℕ) := M × (X × X) × ZMod n

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M] (d : EvenNonce C)

abbrev publicKey : Stmt C := ⟨C.mulG d.1,d.1,rfl⟩

def sourceEnd (z : Output M X n) (log : (M →ₒ (X × X) × ZMod n).QueryLog) :
    Ambient (M × (X × X)) (ZMod n) Bool :=
  (fun ok => !SignatureAlg.signingLogContains log z.1 z.2 && ok) <$>
    (scheme C M).verify (publicKey C d) z.1 z.2

def targetEnd (z : Output M X n) (log : (M →ₒ (X × X) × ZMod n).QueryLog) :
    Ambient (M × (X × X)) (ZMod n) Bool :=
  (fun ok => !log.wasQueried z.1 && ok) <$>
    (scheme C M).verify (publicKey C d) z.1 z.2

def leftGame (x : Prog M X n (Output M X n)) (t : View M X n) : ProbComp Bool :=
  execROM (source t) (withLog (scheme C M) (publicKey C d) d.1 x
    (logView t.L).reverse (sourceEnd C d))

def rightGame (x : Prog M X n (Output M X n)) (t : View M X n)
    (l : List (M × X × X)) : ProbComp Bool :=
  execROM (tagged t) (withLog (scheme C (Bool × M)) (publicKey C d) d.1 (routed x l)
    (taggedLog t.L).reverse (targetEnd C d))

lemma win_answer {D : Type} [SampleableType D] [Fintype D]
    (v : Option D) (f : D → ProbComp Bool) :
    win (answer v >>= f) = pick v (fun e => win (f e)) := by
  cases v with
  | none => exact win_uniform _ f
  | some e => simp [answer, pick]

end
end ProjectB
