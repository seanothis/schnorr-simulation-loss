# Reproducing the proof checks

Use a clean checkout or extract the versioned artifact. Run commands from the directory containing `check.sh`. The reference environment is x86-64 Linux, Bash, GNU core utilities, Git and Python 3.12. The scripts use only Python's standard library and require Python 3.11 or later. Keep LF line endings. Use separate, empty output locations for new runs.

## 1. Inspect before installing Lean

```bash
sha256sum --quiet -c SHA256SUMS
python3 checks/check_table.py
bash check.sh --evidence
```

The first command compares the distributed payload with its manifest. The quick test checks all 40 entries of Table 1. The last command also checks the saved build order, kernel replay lists, named axiom profiles and combined audit output and reruns the [11 finite diagnostics](../checks/README.md). Success ends with `PASS. All 11 finite diagnostics completed.` These steps do not run Lean. The included digests check consistency. Anyone able to change the artifact and its manifest can replace both.

## 2. Obtain the pinned prerequisites

Install [Lean and elan](https://lean-lang.org/install/) with the exact [toolchain](../lean-toolchain), including `lake` and `leanchecker`. Check the version inside the repository. Avoid mixing a system Lean with another installation's standard library. The preparation step may fetch and run third-party code. Inspect the scripts and dependencies first.

| Dependency | Pin |
|---|---|
| Lean | 4.34.1, [reference binary identification](../evidence/toolchain.log) |
| [taproot-lean](https://github.com/dni/taproot-lean/tree/f2c623b6143ec3c2c385357deefba819a251bbfe) | `f2c623b6143ec3c2c385357deefba819a251bbfe` |
| [VCVio](https://github.com/Verified-zkEVM/VCVio/tree/afa6593f15e1e79ecb3cf22fc56191cecb452bb0) | `afa6593f15e1e79ecb3cf22fc56191cecb452bb0` |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) | `d13f23b723b8a846827a245b89c10fc7d3f11612` |

Every Lake package revision comes from the pinned Taproot manifest. See [the complete record](../evidence/inputs.log). The older repository spelling `VCV-io` in that manifest resolves to VCVio. No upstream dependency tree, cache or object file is part of this archive.

**Before obtaining the external sources.** We found no licence grant in the pinned Taproot tree. The full build makes seven local source copies and changes two import lists. Use a checkout you may lawfully use for these steps. Keep the checkout and retained build directory out of any redistributed package. See [third-party notices](../THIRD_PARTY.md) for details. Step 1 works with the distributed files alone.

**With a prepared checkout**, set `TAPROOT_DIR` to its absolute path and skip directly to step 3. Run `export PATH="$(lean --print-prefix)/bin:$PATH"` from the artifact root if your installation lacks a matching `leanchecker` shim. The checkout needs the manifest's Git checkouts under `.lake/packages` and, for the modules used, populated `.lake/build/lib/lean` trees.

**Starting without those dependencies**, use a new directory outside the artifact. Its parent must exist. This is the only project script that requests network access.

```bash
elan toolchain install leanprover/lean4:v4.34.1
lean --version
export PATH="$(lean --print-prefix)/bin:$PATH"
command -v leanchecker
export TAPROOT_DIR="$HOME/taproot-lean-schnorr-4"
bash scripts/prepare.sh "$TAPROOT_DIR"
```

[prepare.sh](../scripts/prepare.sh) fetches the exact commit, retrieves the Mathlib cache and builds selected VCVio targets. No floating update is intended. If cache availability or repository redirects change, preserve the original manifest and record the precise commands used. Do not solve a pin mismatch by updating the dependencies. **Testing boundary** — the reference run started with the packages already built. The network bootstrap is a recipe awaiting a separate clean-machine test.

## 3. Compile from source and replay

```bash
export JOBS=2
bash check.sh --offline
```

This first runs step 1's evidence checks. Then [verify.sh](../scripts/verify.sh) starts in a fresh temporary directory, prints its location and retains the results. It clears `LEAN_PATH` and builds a new one from the temporary outputs and the prescribed package directories. Use `JOBS=1` for limited memory or a larger `TMPDIR` for limited temporary space. Lean, its toolchain and the dependencies must already be installed for disconnected use.

1. [inputs.py](../scripts/inputs.py) checks Git revisions, selected tracked inputs and the toolchain. It verifies seven prepared sources against the pinned checkout. In Curve and Pratt only, the first line `import Mathlib` is replaced by [14 explicit imports](../scripts/Imports.txt). All other bytes of the seven sources are preserved. The local checkout is left untouched.
2. Seven modular imports are built and replayed. Their upstream warnings are retained. The [local compiler driver](../scripts/compile.py) then builds the 71 modules in dependency order with warnings promoted to errors. Each output directory starts empty. No old project object files are imported.
3. [replay.py](../scripts/replay.py) invokes `leanchecker --verbose` in batches. Both the exit status and the exact list of replayed names are checked.
4. [audit.py](../scripts/audit.py) generates a fresh combined import, rejects directly declared local axioms, enumerates local theorem entries using `Lean.collectAxioms` and compares fresh reports with the 318 [named profiles](../evidence/all-axioms.tsv). The module column records the reporting module, which need not define the declaration.
5. [claims.py](../scripts/claims.py) checks 308 numbered local and 53 upstream links against source lines, including repeated links. Lean resolves 349 distinct visible names with `#check`. The six private helpers are checked at source only. This test catches stale references. It cannot certify the mathematical interpretation of a declaration.

Success ends with `Verified 7 upstream modules, 71 local modules and the combined axiom audit.` Inspect `all/NAME.log` for a local compiler failure. For a combined audit failure inspect `audit/AuditAll.log` in the retained directory. With only a timeout or machine failure, record the run as incomplete. Runtime, replay order within a batch and binary hashes can vary. Compare the declarations, dependency sets and module lists.

## 4. Interpret the result

- The [combined record](../evidence/axioms.log) covers 926 theorem entries and 911 distinct names, including generated auxiliaries. The 318 selected reports are a different count. Of these, 312 use only subsets of `propext`, `Classical.choice` and `Quot.sound`.
- Six reports include `Taproot.Secp256k1.n_smul_G._native.native_decide.ax_1_1`. They cover the upstream generator relation and five local declarations. Filter [the TSV](../evidence/all-axioms.tsv) for `native_decide`. The generic comparison and replay analysis do not depend on this native calculation.
- The underlying packages, compiler and checker remain trusted inputs. The Git checks do not authenticate prebuilt dependency objects. This is replay by the Lean toolchain, with no second kernel and no bootstrap of the dependency closure. An earlier diagnostic combined files and changed the import boundary. It did not establish the unmodified separate-file umbrella build, which did not complete.
- Evidence of formal derivability is different from evidence that the game definitions match an intended use. The [claim index](CLAIMS.md) marks the mathematical arguments still outside Lean. See [the preprint build](../paper/README.md) to reproduce the document separately.
