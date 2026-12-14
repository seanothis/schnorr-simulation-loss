"""Compact observable-state tests, occupancy and repeat controls.

The finite table optimiser uses observable address types. It is not a Lean
interpreter. At a shared history, hash values can be renamed independently
because a known valid challenge has exactly one response. Disagreement
contributes only target mass and can be rejected for K >= 2. Signed addresses
cannot give positive payoff at the terminal test. Public hashes at signed,
already queried or invalid addresses contribute at most independent coins.
"""
from fractions import Fraction as R
from functools import cache
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


@cache
def recurrence(n, s, h, w):
    if s == 0:
        return max(R(0), 1 - w) * (R(1) if h else R(1, n))
    b = recurrence(n, s - 1, h, w)
    a = recurrence(n, s - 1, max(h - 1, 0), w / n)
    return b + R(2 * h, n - 1) * max(0, a - b)


@cache
def tables(n, s, q, w, state):
    """0 untouched, 1 public but unsigned, 2 signed. One block per message."""
    k = (n - 1) // 2
    assert k >= 2
    best = R(0)  # a wrong public coordinate rejects
    if 0 in state:
        best = max(best, (1 - w) / n)
    if 1 in state:
        best = max(best, 1 - w)
    if q:
        for i, t in enumerate(state):
            if t == 0:
                nxt = state[:i] + (1,) + state[i + 1:]
                best = max(best, tables(n, s, q - 1, w, nxt))
    if s:
        for m in range(0, len(state), k):
            total = R(0)
            for i in range(m, m + k):
                nxt = state[:i] + (2,) + state[i + 1:]
                total += tables(n, s - 1, q, w / n if state[i] == 1 else w, nxt)
            best = max(best, total / k)
    return best


def check_profiles(n, s, h):
    k = (n - 1) // 2
    # Presample signing draws. The marks are the first h indices.
    counts = [0] * (h + 1)
    useful = covered = 0
    for tape in product(range(k), repeat=s):
        seen = list(dict.fromkeys(tape))
        counts[sum(i < h for i in seen)] += 1
        covered += len(seen) == k
        if h == 1:
            useful += 0 in seen[:k - 1]
    p = [R(t, k**s) for t in counts]
    if h == 1:
        # One message, one hash. Let i=0 be a prechosen marked index.
        # A hit leaves another index unsigned unless i is last of all K
        # first visits. The excluded event has probability Q(s,K)/K.
        hit_rate = 1 - R(k - 1, k)**s
        useful_rate = hit_rate - R(covered, k**s) / k
        assert p[1] == hit_rate and useful_rate == R(useful, k**s)

    # Construct two abstract probability vectors. The final atom receives
    # any residual mass of the second law and zero mass of the first.
    ratios = [R(n**j) for j in range(h)] + [R(n**h, n + 1), R(n**h)]
    first = p[:-1] + [p[h] * (1 - R(1, n)), p[h] / n]
    second = [x / r for x, r in zip(first, ratios)]
    residual = 1 - sum(second)
    assert residual == 1 - sum(x / n**min(j, h - 1) for j, x in enumerate(p))
    first.append(R(0))
    second.append(residual)
    assert sum(first) == sum(second) == 1 and min(first + second) >= 0

    # Breakpoints, intermediate weights, and one weight past the last kink.
    cuts = sorted([R(0)] + ratios)
    weights = cuts + [(a + b) / 2 for a, b in zip(cuts, cuts[1:])] + [cuts[-1] + 1]
    for w in weights:
        g = [max(R(0), 1 - w / n**j) for j in range(h + 1)]
        reserve = sum(m * g[min(j, h - 1)] for j, m in enumerate(p))
        bonus = max(R(0), g[h] / n - g[h - 1])
        test = sum(max(R(0), a - w * b) for a, b in zip(first, second))
        assert reserve + p[h] * bonus == recurrence(n, s, h, w) == test
        if k >= 2 and h == 1:
            # One-message diagnostic. Keep the mark or guess at a fresh
            # address after a useful hit and agreement. At w > 1 a wrong
            # coordinate allows rejection in place of a negative score.
            keep = max(R(0), 1 - w)
            blind = max(R(0), 1 - w / n) / n
            one = keep + useful_rate * max(R(0), blind - keep)
            assert tables(n, s, h, w, (0,) * k) == one
        if k == 2:
            assert tables(n, s, h, w, (0,) * (2 * k)) == test
    tables.cache_clear()
    return len(weights)


def repeated(n):
    # Two equal replies trigger a challenge-zero guess at nonce 1 on a
    # second message, or at an unused index on the same message.
    # The fresh verifier challenge is f in each game.
    nz = range(1, (n + 1) // 2)
    same = raw = count = 0
    for d, i, j, e, u, f in product(nz, nz, nz, range(n), range(n), range(n)):
        first = (i, (i + e * d)%n)
        ordinary = (j, (j + (e if i == j else u) * d)%n)
        uncached = (j, (j + u * d)%n)
        other = 1 if i != 1 else 2
        # Both tests require the same fresh challenge f = 0. For the
        # one-message version, check freshness on every continuing branch.
        if first == ordinary or first == uncached:
            assert other in nz and other not in (i, j)
        assert ((other - f * d)%n == other) == ((1 - f * d)%n == 1)
        if (1 - f * d)%n == 1:
            same += first == ordinary
            raw += first == uncached
        count += 1
    assert R(same, count) == R(1, len(nz) * n)
    assert R(raw, count) == R(1, len(nz) * n * n)
    return count


def main():
    # Order three, singleton coordinate and lift 1. Both messages, all responses.
    for _, t in product(range(2), range(3)):
        rate = R(sum((t - e)%3 == 1 for e in range(3)), 3)
        assert rate - 2 * rate == -R(1, 3) < recurrence(3, 0, 0, R(2)) == 0
    assert tables(5, 2, 1, R(1), (0,) * 2) == R(2, 25)
    assert tables(5, 2, 1, R(1), (0,) * 4) == R(3, 25)
    print("Order 3 at w=2 gives -1/3 versus 0. Order 5 gives 2/25 versus 3/25.")
    cases = sum(repeated(n) for n in (5, 7, 11))
    print(f"Both blind-guess repeat controls verified on {cases} tuples across orders 5, 7 and 11.")
    all_cases = one_message = two_messages = 0
    for n in (3, 5, 7, 11):
        for s in range(7):
            for h in range(1, (n + 1) // 2):
                count = check_profiles(n, s, h)
                all_cases += count
                one_message += count * (n >= 5 and h == 1)
                two_messages += count * (n == 5)
    print(f"Occupancy and abstract-law scores agree with the recurrence on {all_cases} tuples.")
    print(f"Finite tables passed {one_message} one-message, one-hash and {two_messages} two-message tests.")
    print("These finite arithmetic diagnostics do not prove general game statements.")


if __name__ == "__main__":
    main()
