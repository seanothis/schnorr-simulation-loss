# Exact query-bounded simulation loss for randomised Schnorr signatures in Lean

**Doc Block** · X / Twitter `@block2future`  
**Preprint · Revision 4** · **[v1.0.0](RELEASE-NOTES.md)**  
[Read the paper](paper/main.pdf) · [Short explanation](docs/OVERVIEW.md) · [Claim index](docs/CLAIMS.md) · [Reproduce the proofs](docs/REPRODUCE.md)

How much can a particular signing simulation change the probability of a successful forgery? With one signing call, the exact maximum difference is **$2/n^2$ for one external hash** and **$4/n$ for two** under the assumptions below. Here $n$ is the prime subgroup order. These are differences between success probabilities in two experiments.

The same caller runs in both experiments. Write $x$ for strong forgery success in the source game and $y$ for success with the specified response cache and signing simulator. For signing and external hash budgets $s,h$ and weight $w\ge0$, the paper gives a recurrence and a matching caller for

$$
V_{s,h}(w)=\max_A \bigl(x(A)-w\,y(A)\bigr).
$$

A sufficient set of hypotheses for attainment at every weight is two available messages, $K=(n-1)/2\ge2$ normalised nonces and $h\le K$. Theorem 3 gives weaker conditions in some cases. The caller has unrestricted computation and can use a table of discrete logarithms. Both query budgets hold on every branch.

**Scope.** The model uses one key, independent uniform normalised signing nonces and a classical random oracle with uniform scalar answers. It does not evaluate the cost of breaking Bitcoin, verify a hardware wallet or analyse the full BIP 340 implementation. Optimising a lower bound on solver success generally leaves its actual probability undetermined.

For any fixed weight strictly between zero and one and $2\le h\le K$, every caller maximising the comparison has certain source success. That same caller maximises the comparison at every weight from zero to one (Corollary 5).

## Start here

| To check | Open or run |
|---|---|
| Why one and two hashes differ | [Worked example and figure description](docs/OVERVIEW.md) |
| Theorem 3, including attainment | [Sharp.lean](lean/Sharp.lean#L951) and [the proof map](docs/CLAIMS.md) |
| Both budgets and the stronger solver guarantee | [Live.lean](lean/Live.lean#L105) |
| Exact solver success with one hash and certain source success | [Live.lean](lean/Live.lean#L134) |
| Four attainable minima in Table 1 | [TableMinima.lean](lean/TableMinima.lean) and `python3 checks/check_table.py` |
| Saved evidence and all 11 exact diagnostics | `bash check.sh --evidence` on Linux with Python 3.11+ |
| Fresh Lean compilation and kernel replay | [Instructions and dependency pins](docs/REPRODUCE.md) |

## What has been checked

Lean 4.34.1 compiled and replayed 71 local modules and seven prepared Taproot imports. A combined audit checked 318 named reports. Six use one upstream native check of the concrete secp256k1 generator equation. The generic result uses only standard Lean axioms. The build reuses Lake dependencies and replaces two umbrella imports. See [the trust boundary](docs/REPRODUCE.md) and [all named reports](evidence/all-axioms.tsv).

Some results, including the general singleton-message maximum and the application of the finite-alphabet inequality to replay prefixes, have mathematical proofs in the paper. [The claim index](docs/CLAIMS.md#11-remaining-boundaries-and-evidence) distinguishes these from theorems checked in Lean. The finite tests provide separate consistency checks.

## Try the checks locally

Extract the archive and run these commands from the directory containing `check.sh`. On Linux, GNU core utilities and Python 3.11 or later are sufficient for these checks.

```bash
sha256sum --quiet -c SHA256SUMS
python3 checks/check_table.py
bash check.sh --evidence
```

The last command checks the recorded evidence and reruns the numerical tests. A [fresh Lean build and kernel replay](docs/REPRODUCE.md) also needs the pinned dependencies. The reference build used prepared dependencies. Installation over the network on an empty machine remains untested.

## Citation and review

Doc Block. *Exact query-bounded simulation loss for randomised Schnorr signatures in Lean*. Preprint, Revision 4, 14 December 2026. [Version 1.0.0](https://github.com/seanothis/schnorr-simulation-loss/tree/v1.0.0).

Doc Block is a pseudonym. Use the [software citation](CITATION.cff) for the Lean artifact. The [release notes](RELEASE-NOTES.md) describe what the archive includes.

The manuscript and formalisation involved substantial generative AI assistance. See [AI use, author contributions, funding and interests](docs/AI.md).

Original software uses [Apache 2.0](LICENSES/Apache-2.0.txt). The manuscript and prose use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Read [the scope of both licences](LICENSE.md) and [the third-party notices](THIRD_PARTY.md) before reuse. The separate Taproot dependency has no identified redistribution licence at the pinned revision.

For a correction, identify the equation or declaration, the revision, the smallest example exhibiting the issue and the command or argument used to check it. Omit identifying data and private machine paths.
