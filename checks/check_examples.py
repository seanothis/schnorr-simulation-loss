"""Scalar loss and strictness checks, including the zero-hash boundary."""
from fractions import Fraction as R
from functools import cache
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


@cache
def V(n, s, u, w):
    if s == 0:
        return max(R(0), 1 - w) * (R(1, n) if u == 0 else 1)
    b = V(n, s - 1, u, w)
    d = V(n, s - 1, max(0, u - 1), w / n)
    return b + R(2 * u, n - 1) * max(0, d - b)


@cache
def cost(n, s, u):
    if not s or not u:
        return R(0)
    p = R(2 * u, n - 1)
    return (1 - p) * cost(n, s - 1, u) + p * (1 - R(1, n) + cost(n, s - 1, u - 1) / n)


def occupancy(k, s, h):
    return R(sum(set(range(h)) <= set(word) for word in product(range(k), repeat=s)), k**s)


def score(n, s, h, w, x):
    r = max(R(0), (x - V(n, s, h, w)) / w)
    return r, r * max(R(0), r / (h + 1) - R(1, n))


count = 0
for n in [3, 5, 7, 11, 13]:
    k = (n - 1) // 2
    for s, h in product(range(7), range(k + 1)):
        L, D = V(n, s, h, R(1)), cost(n, s, h)
        assert (L < D) == (0 < h <= s)
        assert 0 <= L <= D
        if h == 0:
            assert L == D == 0
        if h == 1:
            assert L == D / n
        if h >= 2:
            assert D - L == R(n - 1, n**h) * occupancy(k, s, h)
            assert (n**h - 1) * (D - L) <= (n - 1) * D
        count += 1
assert cost(5, 1, 1) == R(2, 5) and V(5, 1, 1, R(1)) == R(2, 25)
assert V(7, 1, 2, R(1)) == R(2, 3) - R(2, 21) == 1 - R(3, 7) == R(4, 7)
assert score(5, 1, 1, R(1), R(4, 5)) == (R(18, 25), R(72, 625))
assert score(5, 1, 1, R(5, 6), R(4, 5)) == (R(19, 25), R(171, 1250))
assert score(5, 2, 1, R(1), R(9, 20)) == (R(33, 100), 0)
assert score(5, 2, 1, R(5, 6), R(9, 20)) == (R(17, 50), 0)
assert score(5, 1, 0, R(5, 6), R(1, 4))[1] > score(5, 1, 0, R(1), R(1, 4))[1] and R(1, 4) > R(1, 5)
print('Loss formulas and strictness verified for', count, 'scalar cases, plus manuscript examples.')
print('Scope limited to scalar comparisons.')
