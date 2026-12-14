"""Independent exact check of the paper's singleton formula.
Values use the number of unsigned commitments, with or without a pending mark.
The active marked state has already used the only external hash. With no
pending mark and no hash left a blind fresh output is best if a slot remains,
by challenge uniqueness. A target-only history can be rejected without a query.
The unmarked state retains the choice to sign before its only hash.
"""
from fractions import Fraction as R
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def check(n, limit):
    k = (n - 1) // 2
    assert k >= 2
    # Inclusion-exclusion, independent of the Bellman updates below.
    useful = []
    for s in range(limit + 1):
        allseen = sum((-1)**i * comb(k, i) * (k - i)**s for i in range(k + 1))
        useful.append(1 - R(k - 1, k)**s - R(allseen, k**(s + 1)))
    checks = 0
    pivot = R(n, n + 1)
    weights = [R(0), pivot / 2, pivot, pivot + R(1, 2 * (n + 1)), R(1), R(n + 1, 2), R(n), R(n + 1)]
    for w in weights:
        b = max(0, 1 - w)
        blind = max(R(0), 1 - w / n) / n
        # A, B are indexed by total unsigned commitments. A[0] is an unused sentinel.
        A = B = [R(0)] + [R(b)] * k
        for s in range(limit + 1):
            if s:
                C = [R(0)]
                D = [R(0)]
                for j in range(1, k + 1):
                    hit = blind if j > 1 else R(0)
                    sign = (hit + (j - 1) * A[j - 1] + (k - j) * A[j]) / k
                    C.append(max(R(b), sign))   # already marked, may stop
                    wait = (j * B[j - 1] + (k - j) * B[j]) / k
                    D.append(max(R(b) / n, C[j], wait))  # stop, mark now, or defer
                A, B = C, D
            expected = b + useful[s] * max(0, blind - b)
            assert A[k] == B[k] == expected, (n, s, w, A[k], B[k], expected)
            assert all(isinstance(v, R) for v in A + B)
            checks += 1
    return checks


if __name__ == '__main__':
    ns = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 97, 127]
    count = sum(check(n, 60) for n in ns)
    print("PASS", count, "exact singleton checks, n=5..127 (18 prime orders), s=0..60, eight weights each")
    print("Diagnostic for the mathematical state reduction only.")
