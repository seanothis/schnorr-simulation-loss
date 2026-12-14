# Verification records

These records describe the modular build used for this distribution. See the [reproduction guide](../docs/REPRODUCE.md) for the trust boundary.

| Files | How to read them |
|---|---|
| [freeze.txt](freeze.txt) and [sources.sha256](sources.sha256) | SHA-256 digests for the scientific text, main source including macro definitions, bibliography, import recipe, toolchain, named reports and 71 source files. The text projection covers the abstract through the methods and AI section, then the appendices through the end. |
| [toolchain.log](toolchain.log) and [inputs.log](inputs.log) | Lean binary identification, Git revisions and hashes of the seven modular upstream source files. |
| [reference-objects.sha256](reference-objects.sha256) | Fingerprints of the 78 rebuilt objects by basename. They matched the earlier mathematical build in this environment. No objects are distributed and cross-platform byte identity is not assumed. |
| [upstream-warnings.log](upstream-warnings.log) and [upstream.log](upstream.log) | Four upstream linter or deprecation warnings, followed in the separate replay record by the actual module list. |
| [compile.log](compile.log) and [replay.log](replay.log) | Local build completions and kernel replays. Compiler columns give elapsed whole seconds, event, module and elapsed time for that job. Job durations overlap. |
| [all-axioms.tsv](all-axioms.tsv) | Named reports and their axiom sets. Module gives the location of the report. A dependency can supply the declaration. |
| [AuditAll.log](AuditAll.log) and [axioms.log](axioms.log) | Full combined scan and its summary. The check regenerates the combined import from all sources and reads transitive axiom dependencies. Generated auxiliaries are included. |
| [claims.log](claims.log) | Source-line and declaration checks for the [claim index](../docs/CLAIMS.md). |
| [finite.log](finite.log) | Console output of the 11 exact diagnostics. Counting multiple overlapping grids as independent observations would be misleading. |

The `--evidence` mode checks consistency of these records and runs the arithmetic. Only the `--offline` mode compiles the modules again. Neither command establishes the intended interpretation of the games or the originality of a result.
