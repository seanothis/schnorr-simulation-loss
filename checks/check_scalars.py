"""Exact enumeration of the reserve strategy and the one-hash thresholds."""
from fractions import Fraction as R
from functools import lru_cache
from itertools import product

if not __debug__:
    raise SystemExit('Run with assertions enabled')


@lru_cache(maxsize=None)
def value(n, s, h, w):
    if s == 0:
        return max(R(0), 1 - w) * (R(1) if h else R(1, n))
    stay = value(n, s - 1, h, w)
    hit = value(n, s - 1, max(h - 1, 0), w / n)
    return stay + R(2 * h, n - 1) * max(R(0), hit - stay)


def clipped(n, s, w, x):
    return max(R(0), (x - value(n, s, 1, w)) / w)


def fork(n, a):
    return a * max(R(0), a / 2 - R(1, n))


# Direct average on presampled signing tapes with one reserved mark.
# This checks equations (14) and (15).
budget_count = tape_count = threshold_count = 0
for n in [3, 5, 7, 11, 13]:
    k = (n - 1) // 2
    tau = R(n, n + 1)
    for s in range(7):
        for h in range(2, k + 1):
            # Mark indices 0 through h-1. Retain the final unconsumed one.
            survived = R(0)
            for draws in product(range(k), repeat=s):
                remaining = set(range(h))
                good = R(1)
                for i in draws:
                    if len(remaining) == 1:
                        break
                    if i in remaining:
                        remaining.remove(i)
                        good /= n
                survived += good
                tape_count += 1
            y = survived / k**s
            for w in [R(0), R(1, 5), R(1, 2), tau, R(1)]:
                assert value(n, s, h, w) == 1 - w * y
            budget_count += 1

        # Test both sides of and equality at the one-hash thresholds.
        loss = value(n, s, 1, R(1))
        boundary1, boundary2 = 1 - n * loss, R(3, n + 1)
        xs = {R(i, 20) for i in range(21)}
        for b in (boundary1, boundary2):
            xs.update(x for x in (b - R(1, 1000), b, b + R(1, 1000)) if 0 <= x <= 1)
        for x in xs:
            base = fork(n, clipped(n, s, R(1), x))
            pivot = fork(n, clipped(n, s, tau, x))
            assert (base < pivot) == (x > max(boundary1, boundary2))
            for w in (R(1, 4), tau, (tau + 1) / 2, R(1), R(2), R(n), R(n + 1)):
                assert fork(n, clipped(n, s, w, x)) <= max(base, pivot)
            threshold_count += 1

for s, x, b, p, fb, fp in [
    (1, '0.8', '0.72', '0.76', '0.1152', '0.1368'),
    (2, '0.45', '0.33', '0.34', '0', '0'),
    (1, '0.5', '0.42', '0.4', '0.0042', '0'),
]:
    rb, rp = [clipped(5, s, w, R(x)) for w in (R(1), R(5, 6))]
    assert (rb, rp, fork(5, rb), fork(5, rp)) == tuple(map(R, (b, p, fb, fp)))
print(f'Reserve identity checked for {budget_count} triples and {tape_count} signing tapes.')
print(f'Checked {threshold_count} one-hash scalar cases including equality cases and selected Table 1 rows.')
print('These checks concern scalar arithmetic and signing tapes only.')
