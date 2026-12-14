"""Finite games, explicit probability laws and occupancy by inclusion-exclusion."""
from fractions import Fraction as R
from functools import lru_cache as memo
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def pos(v):
    return max(v, R(0))


@memo(None)
def V(n, s, u, w):
    if s == 0:
        return pos(1 - w) * (R(1, n) if u == 0 else 1)
    stay = V(n, s - 1, u, w)
    hit = V(n, s - 1, max(0, u - 1), w / n)
    return stay + R(2 * u, n - 1) * pos(hit - stay)


def occupancy(n, s, h):
    # Direct inclusion-exclusion: choose j seen marks, forbid h-j, hit each chosen mark.
    K = (n - 1) // 2
    masses = [R(comb(h, j) * sum((-1)**i * comb(j, i) * (K - h + j - i)**s for i in range(j + 1)), K**s)
            for j in range(h + 1)]
    assert sum(masses) == 1 and min(masses) >= 0
    return masses


def profile(n, h, masses, w):
    if h == 0:
        return pos(1 - w) / n
    g = [pos(1 - w / n**j) for j in range(h + 1)]
    g[h] = max(g[h - 1], g[h] / n)
    return sum(a * b for a, b in zip(masses, g))


def laws(n, h, m):
    # List of (P0 atom mass, P1 atom mass) for the all-weight representation, h>0
    parts = [(m[j], R(n**j)) for j in range(h)]
    parts += [(m[h] * (1 - R(1, n)), R(n**h, n + 1)), (m[h] / n, R(n**h))]
    pairs = [(mass, mass / ratio) for mass, ratio in parts]
    spare = 1 - sum(q for p, q in pairs)
    assert spare == 1 - sum(m[j] / n**min(j, h - 1) for j in range(h + 1))
    pairs.append((R(0), spare))
    assert min(min(p, q) for p, q in pairs) >= 0
    assert sum(p for p, q in pairs) == sum(q for p, q in pairs) == 1
    return pairs


def analytical():
    fields = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    vals = closes = thresholds = represented = 0
    for n in fields:
        K = (n - 1) // 2
        for s in range(13):
            for h in range(K + 1):
                m = occupancy(n, s, h)
                d = sum(m[j] * (1 - R(1, n**j)) for j in range(h + 1))
                L = V(n, s, h, R(1))
                assert L == (0 if not h else d / n if h == 1 else d - (n - 1) * m[h] / n**h)
                assert (L < d) == (0 < h <= s)
                if h >= 2:
                    assert (n**h - 1) * (d - L) <= (n - 1) * d
                    assert L == 1 - sum(m[j] * R(1, n**min(j, h - 1)) for j in range(h + 1))
                closes += 1
                knots = {R(0), R(1, 2), R(n, n + 1), R(n**h, n + 1), R(2 * n**h)}
                knots.update(R(n**j) for j in range(h + 1))
                knots = sorted(knots)
                if h:
                    pairs = laws(n, h, m)
                for w in knots + [(x + y) / 2 for x, y in zip(knots, knots[1:])]:
                    assert profile(n, h, m, w) == V(n, s, h, w)
                    if h:
                        assert sum(pos(p - w * q) for p, q in pairs) == V(n, s, h, w)
                        represented += 1
                    vals += 1
            L = V(n, s, 1, R(1))
            cuts = [1 - n * L, R(3, n + 1)]
            near = [v + i * R(1, n**4) for v in cuts for i in (-1, 1)]
            for x in {R(0), R(1), R(1, n), R(2, n), *cuts, *near}:
                if not 0 <= x <= 1:
                    continue
                def score(w):
                    r = pos((x - V(n, s, 1, w)) / w)
                    return r * pos(r / 2 - R(1, n))
                base = score(R(1))
                pivot = score(R(n, n + 1))
                assert (pivot > base) == (x > max(cuts))
                thresholds += 1
        V.cache_clear()
    print('Explicit finite laws:', represented, 'positive-hash profile checks')
    print('Occupancy versus recurrence', vals, 'weights/parameters,',
          closes, 'loss and strictness checks,', thresholds, 'pivot comparisons')


def tablegame(n, m, s, h, w, raw=False):
    """Integer backward induction in two finite table models, w rational.
    m messages, K slots per message. A matched history has visible state per slot
    (public prehash or -1, signed challenge or -1). Every e is represented. Knowing
    the fixed key makes responses bijective in e. Cached repeats keep the first challenge.
    Caller sees all this information on the shared prefix. At a target-only reply
    forced rejection costs no query, so its optimal continuation is zero.
    All node counts are for equally likely tapes padded to their budget.
    No prehash ordering, mark policy, hit count or support-function identity imposed.
    """
    K = (n - 1) // 2
    assert K >= 2 and w >= 0

    @memo(None)
    def visit(t, a, b, l, r):
        # objective is l * number of source wins - r * number of target wins
        # on tapes of common size n*(n*K)^a*n^b. l,r incorporate prefix multiplicities.
        end = 0  # wrong key coordinate gives rejection on both sides
        for f, z in t:
            for e in range(n):
                wins = (1 if f == -1 else n * int(f == e))
                end = max(end, (l * int(z == -1) - r) * wins)
        best = end * (K * n)**a * n**b
        if b:
            for j, (f, z) in enumerate(t):
                if z != -1 or f != -1:
                    candidate = n * visit(t, a, b - 1, l, r)
                else:
                    candidate = sum(visit(t[:j] + ((e, -1),) + t[j + 1:], a, b - 1, l, r) for e in range(n))
                best = max(best, candidate)
            # Other typed hashes are independent coins or ignored repeats.
            best = max(best, n * visit(t, a, b - 1, l, r))
        if a:
            for msg in range(m):
                candidate = 0
                for j in range(msg * K, (msg + 1) * K):
                    f, z = t[j]
                    real = z if z != -1 else f
                    simulated = -1 if raw else z
                    for e in range(n):
                        p = 1 if real == -1 else n * int(e == real)
                        q = 1 if simulated == -1 else n * int(e == simulated)
                        if not p:
                            continue  # target-only continuation may always reject
                        assert q
                        next_t = t[:j] + ((f, e),) + t[j + 1:]
                        if p == q:
                            candidate += p * visit(next_t, a - 1, b, l, r)
                        else:
                            candidate += visit(next_t, a - 1, b, l * p, r * q)
                best = max(best, candidate)
        return best

    v = R(visit(((-1, -1),) * (K * m), s, h, w.denominator, w.numerator),
          w.denominator * n * (K * n)**s * n**h)
    count = visit.cache_info().currsize
    visit.cache_clear()
    return v, count


def tables():
    cases = states = 0
    for n, m, limit in [(5, 2, 2), (5, 1, 2), (7, 2, 1)]:
        for s in range(limit + 1):
            for h in range(3):
                for w in (R(0), R(1, 2), R(n, n + 1), R(1), R(3, 2), R(n**2, n + 1), R(n), R(n + 2)):
                    v, c = tablegame(n, m, s, h, w)
                    assert v <= V(n, s, h, w)
                    if m >= 2 or (h >= 2 and w <= 1):
                        assert v == V(n, s, h, w), (n, m, s, h, w, v, V(n, s, h, w))
                    cases += 1
                    states += c
    single = tablegame(5, 1, 2, 1, R(1))[0]
    assert single == R(2, 25) < V(5, 2, 1, R(1)) == R(3, 25)
    print('Observable-history table games', cases, 'objectives,', states, 'states incl. terminal.')
    print('One-message exception', single, 'vs', V(5, 2, 1, R(1)))
    for n in (5, 7):
        raw = tablegame(n, 2, 2, 0, R(1), True)[0]
        cached = tablegame(n, 2, 2, 0, R(1))[0]
        assert raw == R(2, n**2) and cached == 0
        print('Two signings, zero external queries, n =', n, 'uncached table maximum', raw, 'cached table maximum', cached)


def tapes():
    # Consume draws until a single pending entry remains. No DP. Count all passing
    # challenge tapes including arbitrary unused draws and repeated responses.
    total = cases = 0
    for n in (5, 7, 11, 13):
        k = (n - 1) // 2
        for h in range(2, k + 1):
            for s in range(7):
                good = 0
                for tape in product(range(k), repeat=s):
                    marks = set(range(h))
                    tests = 0
                    for a in tape:
                        if len(marks) == 1:
                            break
                        if a in marks:
                            marks.remove(a)
                            tests += 1
                    assert marks
                    good += n**(s - tests)
                    total += 1
                assert R(good, (n * k)**s) == 1 - V(n, s, h, R(1))
                cases += 1
    print('Reserve policy', cases, 'parameter triples,',
          total, 'nonce tapes with exact counts of accepting target completions')


if __name__ == '__main__':
    tables()
    tapes()
    analytical()
    print('PASS. Finite, abstract checks only.')
