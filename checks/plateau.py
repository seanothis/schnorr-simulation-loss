"""Exact-rational checks for Section 5.2.

Checks scalar inequalities and abstract finite conditional laws. These tests
do not establish reachability by a caller, the VCVio semantics, kernel replay,
a claim of optimality for the solver, or a claim about a deployed system.
"""

from fractions import Fraction as R
from functools import lru_cache
from itertools import product
from math import floor

if not __debug__:
    raise RuntimeError("Run without -O so the checks execute.")

NS = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def pos(t):
    return max(R(0), t)


def G(n, h, t):
    v = pos((n * t - 1) / (n - 1))
    return v * pos(v / h - R(1, n))


def lines(n, h, v):
    return [(2 * i * n * v - h * i * (i + 1)) / n**2 for i in range(n)]


def pair(P):
    """Mean and distinct-answer pair mass given a fixed pre-answer prefix."""
    total = sum(P)
    n = len(P)
    return total / n, (total**2 - sum(x * x for x in P)) / n**2


def scalar_checks():
    count = beyond = fractional = full = 0
    grid = {R(i, 20) for i in range(21)}
    for n in NS:
        for h in range(1, n + 3):
            cut = R(h + 1, n) - R(h, n * n)
            special = (cut, R(h + 1, n), R(1, n))
            near = {x + d for x in special for d in (-R(1, n**3), 0, R(1, n**3))
                    if 0 <= x + d <= 1}
            for t in grid | near:
                v = pos((n * t - 1) / (n - 1))
                g = G(n, h, t)
                f = t * pos(t / (h + 1) - R(1, n))
                assert g >= f and ((g > f) == (t > cut))
                z = R(n, h) * v
                k = min(n - 1, floor(z))
                values = lines(n, h, v)
                c = max(values)
                assert values[k] == c
                assert c == g + (h * (z - k) * (1 - z + k) / n**2 if z >= 1 else 0)
                # Scalar relaxation only. This vector realises the piecewise
                # lower line exactly with mean v/h. No game claim follows.
                P = [R(1)] * k + [z - k] + [R(0)] * (n - k - 1)
                assert len(P) == n and all(0 <= p <= 1 for p in P)
                assert pair(P) == (v / h, c / h)
                count += 1
                beyond += h > n
                fractional += z > 1 and int(z) != z
                full += z == n
    print(f"PASS (30), (33): {count} scalar cases including {beyond} with h>n, "
          f"{fractional} with nonintegral z>1 and {full} with z=n.")


def mixture_checks():
    count = zero = 0
    # Mix two prefix types after evaluating both completions at a common
    # prefix. Collapse duplicate (mean, pair mass) summaries before testing.
    for n in (3, 5):
        laws = {pair(P) for P in product((R(0), R(1, 3), R(1)), repeat=n)}
        for (f1, pair1), (f2, pair2) in product(laws, repeat=2):
            for h in (1, 2, 3, n + 1):
                for weight in (R(1, 7), R(1, 2), R(1), R(0)):
                    q = h * (f1 * weight + f2 * (1 - weight))
                    if q > 1:
                        continue
                    mass = h * (pair1 * weight + pair2 * (1 - weight))
                    # Evaluate the envelope at q itself, before relaxing q to v.
                    assert mass >= max(lines(n, h, q))
                    count += 1
                    zero += mass == 0
    print(f"PASS (33): {count} abstract two-prefix mixtures with q<=1, "
          f"including {zero} with zero pair mass.")


@lru_cache(None)
def V(n, s, u, w):
    """Compute (4) directly without using the manuscript's closed forms."""
    K = (n - 1) // 2
    if s == 0:
        return pos(1 - w) * (R(1, n) if u == 0 else R(1))
    b = V(n, s - 1, u, w)
    a = V(n, s - 1, max(u - 1, 0), w / n)
    return b + R(u, K) * pos(a - b)


def certificate(n, s, h, x, w):
    return max(pos(x - V(n, s, h, R(1))), pos((x - V(n, s, h, w)) / w))


def weight_checks():
    count = threshold = 0
    for n in (3, 5, 7, 11):
        tau = R(n, n + 1)
        for h in range(1, (n - 1) // 2 + 1):
            best = tau if h == 1 else R(1)
            for s in (0, 1, 2, 4):
                L = V(n, s, h, R(1))
                points = {R(j, 10) for j in range(11)}
                if h == 1:
                    limit = max(1 - n * L, R(3 * n - 1, n * (n + 1)))
                    points.update(limit + d for d in (-R(1, n**3), 0, R(1, n**3))
                                  if 0 <= limit + d <= 1)
                for x in points:
                    star = certificate(n, s, h, x, best)
                    if h == 1:
                        base = certificate(n, s, h, x, R(1))
                        assert (G(n, h, star) > G(n, h, base)) == (x > limit)
                        threshold += 1
                    for w in (R(1, n**2), R(1, 2), tau, R(1), R(3, 2), R(n), R(n * n)):
                        a = certificate(n, s, h, x, w)
                        assert a <= max(star, R(1, n))
                        assert G(n, h, a) <= G(n, h, star)
                        if h >= 2:
                            assert G(n, h, a) == G(n, h, star)
                        count += 1
    print(f"PASS plateau and weight comparisons: {count} scalar cases. "
          f"PASS (31): {threshold} strict-gain comparisons including boundaries.")
    # An upper budget need not be exhausted. In the n=5 model, a blind
    # output with no calls can give x=1/n by a unique uniform challenge.
    # This separates equality of G scores from equality of their inputs.
    n, s, h, x = 5, 1, 2, R(1, 5)
    assert (V(n, s, h, R(1)), V(n, s, h, R(5))) == (R(4, 5), 0)
    a1, a5 = (certificate(n, s, h, x, w) for w in (R(1), R(5)))
    assert a1 == 0 < a5 == R(1, 25)
    assert G(n, h, a1) == G(n, h, a5) == 0
    print("PASS negative control: a_1=0, a_5=1/25, both G_2 scores vanish. "
          "The identity objective is monotone but fails the plateau test.")


if __name__ == "__main__":
    scalar_checks()
    mixture_checks()
    weight_checks()
    print("Scope: exact scalar and abstract finite conditional-law diagnostics only.")
