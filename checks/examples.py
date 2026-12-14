"""Exact arithmetic for Table 1, the common cutoff and equation (33)."""
from fractions import Fraction as R

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

n = 5


def pos(t):
    return max(R(0), t)


def v(t):
    return pos((n * t - 1) / (n - 1))


def F(t):
    return t * pos(t / 2 - R(1, n))


def G(t):
    return v(t) * pos(v(t) - R(1, n))


def lattice(h, t):
    return max((2 * k * n * v(t) - h * k * (k + 1)) / n**2 for k in range(n))


# Check the raw input and score columns. check_table.py handles all ten columns.
rows = """1 0.80 0.08 0.72 0.76 0.1152 0.1368 0.2925 0.35
2 0.45 0.12 0.33 0.34 0 0 0 0
2 0.48 0.12 0.36 0.376 0 0 0 0.0044
1 0.50 0.08 0.42 0.40 0.0042 0 0.020625 0.0125"""
for row in rows.splitlines():
    s, x, L, a, b, f, g, u, w = map(R, row.split())
    assert L == (1 - R(1, 2)**int(s)) * R(n - 1, n * n)
    assert a == pos(x - L) and b == pos(x - (1 - x) / n)
    assert (F(a), F(b), G(a), G(b)) == (f, g, u, w)
    if s == 1:
        assert max(1 - n * L, R(3, n + 1)) == max(1 - n * L, R(3 * n - 1, n * (n + 1))) == R(3, 5)
    if x == R(48, 100):
        assert lattice(1, b) == R(8, 1000) > G(b)
print('Score columns passed for all four rows. Third-row bound from (33) = 1/125.')
count = 0
for n in (3, 5, 7, 11, 13, 17, 19):
    for h in range(1, n + 1):
        for j in range(101):
            t = R(j, 100)
            z = n * v(t) / h
            k = min(n - 1, int(z))
            inc = R(0) if z <= 1 else h * (z - k) * (1 - z + k) / n**2
            assert lattice(h, t) == v(t) * pos(v(t) / h - R(1, n)) + inc
            count += 1
print(count, 'finite-alphabet comparisons. These are scalar checks only.')
