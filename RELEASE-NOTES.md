# v1.0.0 · Exact simulation loss for randomised Schnorr signatures

**Doc Block** · X / Twitter `@block2future`

How much can replacing a signer with a simulator change the probability of a successful forgery? For a particular randomised Schnorr comparison, this preprint gives an upper bound and a matching caller for each nonnegative weight under the stated assumptions.

With one signing call, the maximum additive difference is $2/n^2$ for one external hash and $4/n$ for two. Here $n$ is the prime subgroup order, with at least two normalised nonces and two messages available. Both experiments run the same caller within both query budgets. The model allows unlimited computation. These values measure the loss of a proof step and give no practical estimate of Bitcoin forgery risk.

This first software release accompanies mathematical Revision 4. It includes the preprint and sources, 71 Lean modules, the claim index, instructions for rebuilding seven external imports locally, and 11 exact finite test programs. The external dependencies are obtained separately.

- [Read the paper](https://github.com/seanothis/schnorr-simulation-loss/blob/v1.0.0/paper/main.pdf) or start with the [worked example](https://github.com/seanothis/schnorr-simulation-loss/blob/v1.0.0/docs/OVERVIEW.md).
- [Inspect the claim index](https://github.com/seanothis/schnorr-simulation-loss/blob/v1.0.0/docs/CLAIMS.md) for the boundary between Lean and mathematical proofs.
- From the root of the extracted tree run `bash check.sh --evidence` on Linux with Python 3.11+. For a fresh Lean replay, follow [the reproduction guide](https://github.com/seanothis/schnorr-simulation-loss/blob/v1.0.0/docs/REPRODUCE.md).

The recorded Lean 4.34.1 build reused pinned lower dependencies. Six of 318 named reports include the same upstream native check of a concrete generator relation. The generic result does not rely on that check. The network bootstrap has not been tested from an empty machine.

The [AI disclosure](https://github.com/seanothis/schnorr-simulation-loss/blob/v1.0.0/docs/AI.md) describes substantial assistance with mathematics, formal proofs and writing. The author holds a financial interest in Bitcoin. The project received no external funding.

Original software is licensed under Apache 2.0. The paper and prose use CC BY 4.0. [Scope and attribution](https://github.com/seanothis/schnorr-simulation-loss/blob/v1.0.0/LICENSE.md).
