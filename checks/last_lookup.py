"""Finite conditional-probability checks for Section 5.2.
Only scalar outcome labels, with no curve or actual solver code.
The empty and nonempty pre-append traces are evaluated exactly.
"""
from fractions import Fraction as R
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def check(n, h, t):
    # t already-used slots, then one fresh verifier miss. The fixed candidate
    # accepts just answer label zero. All earlier answers can be ignored.
    p = q = g = 0
    for first, second in product(range(n), repeat=2):
        p += (first == 0)
        q += (first == 0 and t + 1 <= h)
        g += (first == 0 and second == 0 and first != second)
    p, q, g = [R(a, n * n) for a in (p, q, g)]
    assert p == R(1, n) and q == (p if t < h else 0) and g == 0
    assert p <= q + (1 - q) / n
    if n == 5 and h == 1:
        print('n=5, h=1, preceding misses', t, ': p,q,gamma =', p, q, g)
    return 1


def paired(n):
    # One live position, its answer drawn twice independently.
    # "both" requires success and two distinct labels.
    for a in range(n + 1):
        p = R(a, n)
        g = R(sum(x < a and y < a and x != y for x, y in product(range(n), repeat=2)), n * n)
        assert g == p * (p - R(1, n)) and g <= 1 - R(1, n)
    # All labels accepted, hence the distinct-answer ceiling is attained.
    assert g == 1 - R(1, n) and g + (1 - g) / n == 1 - R(1, n) + R(1, n * n)
    # Diagnostic for conditioning only on reachability (hidden prefix bit).
    # In one prefix both pass, in the other both fail. The two completions
    # after seeing the prefix are independent degenerate coins.
    assert (R(1)**2 + R(0)**2) / 2 == R(1, 2) > R(1, 2)**2
    return n + 1


ns = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
print('PASS', sum(check(n, h, t) for n in ns for h in range(1, 11) for t in range(h + 1)),
      'verifier-only positions.')
print('PASS', sum(paired(n) for n in ns), 'one-position acceptance-set sizes.')
print('These finite checks concern answer labels only.')
