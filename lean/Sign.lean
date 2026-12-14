import Milestone
import CacheReview

/-! Local ROM laws for the pinned BIP 340 algorithm at a fixed normalized key.
The expressions use the actual `SignatureAlg` projections inside the cache
interpreter. No assumption is made about prior entries in the cache. -/

open Taproot Taproot.BIP340Security OracleSpec OracleComp

namespace ProjectB

section Runtime
variable {M C D : Type} [DecidableEq M] [DecidableEq C] [SampleableType D]

/-- Use the local decidable equality on hash addresses. The pinned runtime
selects classical equality when elaborated. These instances are equal. -/
theorem runtime_run (oa : OracleComp (unifSpec + (M × C →ₒ D)) Bool) :
    (FiatShamir.runtime (Commit := C) (Chal := D) M).evalDist oa =
      𝒟[Prod.fst <$> (simulateQ (M × C →ₒ D).romImpl oa).run ∅] := by
  rw [FiatShamir.runtime_eq_runtimeWithCache_empty, FiatShamir.runtimeWithCache_evalDist]
  congr 6
  apply Subsingleton.elim

end Runtime

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
    [DecidableEq E] [DecidableEq X] (C : Curve n E X) [DecidableEq M]

theorem sign_rom (d : EvenNonce C) (m : M)
    (cache : (M × (X × X) →ₒ ZMod n).QueryCache) :
    (simulateQ (M × (X × X) →ₒ ZMod n).romImpl
      ((scheme C M).sign ⟨C.mulG d.1,d.1,rfl⟩ d.1 m)).run cache =ᵈ (do
        let k ← $ᵗ (EvenNonce C)
        let z ← CacheReview.ro (m,(model C d id).com k) cache
        pure (((model C d id).com k,(model C d id).reply k z.1), z.2)) := by
  simp only [scheme, FiatShamir.inROM, FiatShamir, simulateQ_bind, StateT.run_bind]
  rw [simulateQ_romImpl_liftM_run, bind_map_left]
  refine ((commitment_law C d).bind_left _).trans ?_
  simp only [bind_assoc, pure_bind,
    simulateQ_romImpl_liftM_run, sigma, map_pure, simulateQ_pure, StateT.run_pure]
  simp_rw [← CacheReview.simulate_lookup cache]
  rfl

theorem verify_rom (d : EvenNonce C) (m : M) (c : X × X) (r : ZMod n)
    (cache : (M × (X × X) →ₒ ZMod n).QueryCache) :
    Prod.fst <$> (simulateQ (M × (X × X) →ₒ ZMod n).romImpl
      ((scheme C M).verify ⟨C.mulG d.1,d.1,rfl⟩ m (c,r))).run cache =
        ((model C d id).accept c · r) <$> (Prod.fst <$> CacheReview.ro (m,c) cache) := by
  simp only [scheme, FiatShamir.inROM, FiatShamir, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure]
  simp only [bind_pure_comp, Functor.map_map]
  simp_rw [← CacheReview.simulate_lookup cache]
  rfl

theorem key_rom (cache : (M × (X × X) →ₒ ZMod n).QueryCache) :
    (simulateQ (M × (X × X) →ₒ ZMod n).romImpl
      (scheme C M).keygen).run cache =ᵈ (do
        let d ← $ᵗ (EvenNonce C)
        pure (((⟨C.mulG d.1,d.1,rfl⟩ : Stmt C), d.1), cache)) := by
  change (simulateQ (M × (X × X) →ₒ ZMod n).romImpl (liftM (keyGen C).gen)).run cache =ᵈ _
  rw [simulateQ_romImpl_liftM_run]
  simpa only [map_bind, map_pure] using (key_law C).map (fun v => (v,cache))

#print axioms runtime_run
#print axioms sign_rom
#print axioms verify_rom
#print axioms key_rom

end ProjectB
