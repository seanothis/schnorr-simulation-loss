# Third-party notices and scope

The proof sources build on [taproot-lean](https://github.com/dni/taproot-lean/tree/f2c623b6143ec3c2c385357deefba819a251bbfe), [VCVio](https://github.com/Verified-zkEVM/VCVio/tree/afa6593f15e1e79ecb3cf22fc56191cecb452bb0) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Their sources and compiled libraries are obtained separately. See [dependency pins and transformations](docs/REPRODUCE.md).

## VCVio and Mathlib

The pinned trees carry the [Apache License 2.0](LICENSES/Apache-2.0.txt). We retain the following notices for VCVio interfaces and short proof patterns relevant to the local specialisations. Paths below are relative to the VCVio source directory at the pinned revision.

| Source and original notice | Use in this development |
|---|---|
| [CryptoFoundations/FiatShamir/Sigma/Reductions.lean](https://github.com/Verified-zkEVM/VCVio/blob/afa6593f15e1e79ecb3cf22fc56191cecb452bb0/VCVio/CryptoFoundations/FiatShamir/Sigma/Reductions.lean). Copyright (c) 2024 Devon Tuma. All rights reserved. Authors Devon Tuma and Quang Dao. | ScorePlus and Live specialise the rewrite argument to the specified reduction, fallback and mass bounds. |
| [CryptoFoundations/FiatShamir/Sigma/Stateful/Hops.lean](https://github.com/Verified-zkEVM/VCVio/blob/afa6593f15e1e79ecb3cf22fc56191cecb452bb0/VCVio/CryptoFoundations/FiatShamir/Sigma/Stateful/Hops.lean). Copyright (c) 2026 Quang Dao. All rights reserved. | Simulator uses the typed stateful simulation with a memoising adapter. |
| [CryptoFoundations/ReplayFork.lean](https://github.com/Verified-zkEVM/VCVio/blob/afa6593f15e1e79ecb3cf22fc56191cecb452bb0/VCVio/CryptoFoundations/ReplayFork.lean). Copyright (c) 2026 Quang Dao. All rights reserved. | FirstH and Ceiling specialise guarded replay to the selected indices and bound its mass. |
| [EvalDist/ProbabilityBounds.lean](https://github.com/Verified-zkEVM/VCVio/blob/afa6593f15e1e79ecb3cf22fc56191cecb452bb0/VCVio/EvalDist/ProbabilityBounds.lean). Copyright (c) 2026 Devon Tuma. All rights reserved. | LastSlot uses probability comparison steps for the last classification position. |

## Taproot

The pinned checkout supplies the curve interface, transcript sampler and existing security results. We found no licence grant in that tree. Its public availability does not convey a general right to redistribute it. The licences in this release cover only our contributions.

[The bridge](lean/BIP340Bridge.lean#L20-L71) uses the upstream sampler and normalisation argument. Its short sampling calculation follows the same steps as [the upstream proof](https://github.com/dni/taproot-lean/blob/f2c623b6143ec3c2c385357deefba819a251bbfe/Taproot/BIP340Security.lean#L296-L298). The [ordinary reduction](lean/BIP340Bridge.lean#L108-L119) specialises the upstream theorem as in [Summary](https://github.com/dni/taproot-lean/blob/f2c623b6143ec3c2c385357deefba819a251bbfe/Taproot/Summary.lean#L206-L221). The types and bounds in [Transfer](lean/Transfer.lean#L46-L50) and [Handoff](lean/Handoff.lean#L53-L55) reflect [that interface](https://github.com/dni/taproot-lean/blob/f2c623b6143ec3c2c385357deefba819a251bbfe/Taproot/BIP340Security.lean#L413-L425). We claim no novelty for those upstream results.

The full [build](scripts/verify.sh) uses a separate checkout and copies seven files to a local working directory. It replaces the umbrella import in `Curve` and `Pratt` there. The working directory is retained for inspection. This release contains no Taproot module, altered upstream file, binary or dependency cache. Anyone preparing or sharing such copies needs an appropriate basis for doing so. The [evidence-only check](docs/REPRODUCE.md) needs no upstream checkout.

## Other materials

Cited works and trademarks remain subject to their own terms. All original dependency notices and licences remain in force. No endorsement is implied.
