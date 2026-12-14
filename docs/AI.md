# Use of generative AI

The paper's “Methods, provenance and AI assistance” section forms part of the scientific record. The use of these systems extended to research, proof development and writing.

- OpenAI ChatGPT and Codex generated substantial parts of the manuscript and mathematical exposition. They proposed and challenged arguments, wrote and debugged Lean, helped search the literature and prepare references, and produced verification code, tables, figure code, typesetting and release documentation.
- Google Gemini and Gemini Deep Research contributed criticism and earlier literature searches. Gemini also reviewed the manuscript and suggested comparing replay bounds and their weight thresholds. That manuscript review did not verify the Lean archive.
- Additional AI-assisted analyses working from the same development contributed proof modules, counterexamples, the converse, finite averaging, score comparisons, the solver separation and finite constructions. They shared inputs. Repeated model review does not constitute independent human peer review.
- The figure is deterministic TikZ generated from the displayed formulas. The finite tests use specified mathematical inputs. No empirical wallet, user or transaction dataset was used.

The sources retain historical namespaces and module names such as `ProjectB` and `Referee`. These are internal development labels. The dated “Private research” comment in Sharp.lean records its original development context. It has been preserved to keep the Lean source hashes stable. See the [licence file](../LICENSE.md) for reuse terms. References to submitted work concern internal review. They imply no external referee or journal endorsement. Where an older comment describes a goal as open, use the [current claim index](CLAIMS.md) to locate later results.

Lean checks formal declarations relative to their imports and axioms. A person still has to check the model, quantifiers, paper arguments, source attributions and relevance to real protocols. All scientific claims are subject to correction. No AI system is credited as an author.

## Author contributions

Doc Block conceived and directed the research, supervised the AI-assisted mathematical development and verification, and accepts responsibility for the manuscript.

## Funding

This research received no external funding.

## Competing interests

The author holds a financial interest in Bitcoin.
