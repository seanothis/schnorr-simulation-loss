# Why the last verification matters

[Paper](../paper/main.pdf) · [Theorem index](CLAIMS.md) · [Exact checks](../checks/README.md)

A security proof often replaces a real signer with a simulated signer. A caller may see a difference in the two conversations. To win the experiment it must also return a verifying signature that satisfies the freshness rule. These two requirements can give very different numbers.

## A small example

Imagine a prime group of order 7 with three possible normalised signing nonces, at least two messages and at most one signing call. A hash call can reveal the challenge attached to one possible commitment and message. Think of that address as marked. A signing call selects the nonce uniformly. For the example the marks are distinct commitments on the same message that is signed. The caller in the comparison can afford unlimited computation, including recovering the signing scalar from the public point.

| External hash budget | Largest possible difference in success | Lowest simulated success if source success is certain |
|---|---|---|
| One | 2/49 | 1 |
| Two | 4/7 | 3/7 |

With **one mark**, signing at the mark consumes the only known unsigned challenge. A fresh verification at another address has at most one accepting challenge. The matching construction uses a second message and a valid commitment with exactly one accepting challenge out of seven. A caller attaining the maximum difference has source success 5/7 and simulated success 33/49. Subtraction gives 2/49. Insisting on source success one instead forces simulated success one.

With **two marks**, at most one is consumed by signing. The caller can still use the remaining mark. The probability of hitting a mark is 2/3 and the chance of disagreement there is 6/7. In this example their product, 4/7, is attainable as a success difference. The proofs use a single caller that acts on observations available in its experiment. A rule that could read the simulator's hidden tables would give the wrong optimisation problem.

These are deliberately tiny parameters. Their role is to make the exact comparison visible. They give no estimate of practical forgery success.

## Figure 1 in words

The left panel plots source success horizontally and simulated success vertically. For one signing and two hashes, simulated success lies on or above both lines $y=x/7$ and $y=x-4/7$. They meet at $(2/3,2/21)$. This point and $(1,3/7)$ are both attained. The diagram does not require the entire boundary to be attained.

The right panel measures the largest value of $x-wy$ as the weight increases. It falls along a straight line from 1 at weight zero to 4/7 at weight one, then along a second line to zero at weight seven. It stays at zero thereafter. Different attainable pairs supply the two slopes.

## What weights add

At a given source success $x$, a positive weight gives the constraint $y\ge(x-V_{s,h}(w))/w$. An exact maximum of a difference need not give an exact minimum at every prescribed $x$. Table 1 proves four particular minima by exhibiting matching callers. In its third row the certified lower bound on solver success, including the existing fallback, rises from 0.20 to 0.20352. That calculation alone does not determine the solver's actual success.

A special case admits a stronger conclusion. With one external hash and certain source success, the best conventional score is $1/2-1/n$, while the same solver succeeds with probability $1-1/n+1/n^2$. Both statements appear together in [one_hash](../lean/Live.lean#L134).

## How to read the evidence

Read Sections 2–3 for the games and the construction. Section 4 derives the additive loss. Section 5 treats the solver, Section 6 connects the mathematics to Lean and Sections 7–8 locate the result in the literature and delimit its applicability. The [claim index](CLAIMS.md) lists assumptions and distinguishes formal results from arguments on paper. The PDF has searchable text and bookmarks. The source, this overview and the exact numeric tables offer alternative ways to read the content. The PDF is not tagged for PDF/UA.
