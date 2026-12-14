"""Finite matched-table optimisation and tape enumeration.

Compare two exact calculations for a finite abstraction of the matched
experiments in manuscript Sections 3 and 4 and Appendix A.1. The left
calculation retains actual answer labels at every possible commitment for
each message. The right calculation enumerates all signing tapes directly.
Both calculations are independent of the other scripts in this directory.

The abstraction uses the following assumptions.
* A present signature fixes a unique response for its challenge. Label each
  possible response by that challenge. A valid output at a previously signed
  address cannot be fresh on the strong side. A failed output is available.
* A disagreement can be recognised and the target can be made to reject.
  On common histories S and H are determined by the observations at a fixed
  generated statement. Off-image addresses can never win or be signed.
  Their only new random answers can be simulated by independent coins.
* A maximum over deterministic actions suffices as mixing is linear.
  Budgets are upper bounds. The table recursion allows stopping at every
  node, hashing after signatures, repeated requests and adaptive choices.

These finite checks do not prove the assumptions, a universal result, or
correspondence with Lean. No concrete cryptographic implementation is used.
"""
from functools import lru_cache
from fractions import Fraction as R
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def trial(k, m, s, h, weights):
    n = 2 * k + 1
    N = k * m

    def st(U, i, t):
        return U[:i] + (t,) + U[i + 1:]

    @lru_cache(None)
    def opt(S, H, r, g, A, B):
        # S and H store challenges or -1 for absence. Each block of k slots
        # belongs to one message. r signings and g external calls remain.
        # Return n*(n*k)**(r+g) times the optimal value of A*x - B*y.
        # All recursion is integer arithmetic. Averaging over one signing
        # index costs a factor k. A new challenge costs another factor n.
        scale = (n * k)**(r + g)
        stop = max([0] + [
            (A * int(S[i] < 0) - B) * (n * int(H[i] == label) if H[i] >= 0 else 1)
            for i in range(N) for label in range(n)
        ])
        v = stop * scale
        if r:
            for j in range(m):
                a = 0
                for i in range(k * j, k * (j + 1)):
                    if S[i] >= 0:
                        a += n * opt(S, H, r - 1, g, A, B)
                    elif H[i] >= 0:
                        # The common response has mass 1 on the source
                        # and 1/n on the target. Other branches contribute 0.
                        a += opt(st(S, i, H[i]), H, r - 1, g, n * A, B)
                    else:
                        a += sum(opt(st(S, i, e), H, r - 1, g, A, B) for e in range(n))
                v = max(v, a)
        if g:
            for i in range(N):
                if H[i] >= 0 or S[i] >= 0:
                    a = k * n * opt(S, H, r, g - 1, A, B)
                else:
                    a = k * sum(opt(S, st(H, i, e), r, g - 1, A, B) for e in range(n))
                v = max(v, a)
        return v

    def average(w):
        # Enumerate full tapes, including any unused suffix. With just
        # one message and one mark, remove the gain exactly when that
        # mark is the last first appearance among all k indices.
        def p(a):
            return max(R(0), a)
        if h == 0:
            return p(1 - w) / n
        t = R(0)
        for tape in product(range(k), repeat=s):
            hset = {x for x in tape if x < h}
            if len(hset) < h:
                t += p(1 - w / n**len(hset))
                continue
            if (m == 1 and h == 1 and set(tape) == set(range(k))
                    and tape.index(0) == max(tape.index(i) for i in range(k))):
                t += p(1 - w)
            else:
                t += max(p(1 - w / n**(h - 1)), p(1 - w / n**h) / n)
        return t / k**s

    for w in weights:
        w = R(w)
        root = (-1,) * N
        val = R(opt(root, root, s, h, w.denominator, w.numerator),
                n * (n * k)**(s + h) * w.denominator)
        rhs = average(w)
        if val != rhs:
            raise AssertionError((k, m, s, h, w, val, rhs))
    print("PASS", k, m, s, h, len(weights), opt.cache_info().currsize, flush=True)
    opt.cache_clear()
    return len(weights)


if __name__ == "__main__":
    print("status K messages s h weights memoised_states")
    count = 0
    for k in (2, 3):
        n = 2 * k + 1
        for s in range(5):
            count += trial(k, 1, s, 1, [0, R(n, n + 1), R(2 * n + 1, 2 * (n + 1)), 1, 2, n, n + 1])
    for s in range(3):
        count += trial(2, 2, s, 2, [0, R(1, 2), 1, 4, R(25, 6), 5, 7, 25, 26])
    print("PASS", count, "exact comparisons in the finite table model.")
