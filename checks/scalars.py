"""Scalar and finite conditional-probability checks for Section 5.2."""
from fractions import Fraction as R
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def pos(t):
    return max(R(0), t)


def score(n, h, y):
    return y * pos(y / (h + 1) - R(1, n))


def earlier(n, h, y):
    v = pos((n * y - 1) / (n - 1))
    return v * pos(v / h - R(1, n))


def certificate(n, h, y):
    v = pos((n * y - 1) / (n - 1))
    return max((2 * k * n * v - h * k * (k + 1)) / n**2 for k in range(n))


def check():
    n = 5
    for s, x, u, t, p, b in [
        (1, '0.8', '0.72', '0.76', '0.1152', '0.1368'),
        (2, '0.45', '0.33', '0.34', '0', '0'),
        (1, '0.50', '0.42', '0.40', '0.0042', '0'),
    ]:
        x = R(x)
        L = R(4, 25) * (1 - R(1, 2)**s)
        assert pos(x - L) == R(u) and pos(x - (1 - x) / n) == R(t)
        assert score(n, 1, R(u)) == R(p) and score(n, 1, R(t)) == R(b)
        print('Table 1', s, x, L, R(u), R(t), R(p), R(b))
    q = R(1, 10)
    assert q * q - q / n == -R(1, 100) < earlier(n, 1, q) == 0
    a = R('0.48')
    u = a - R('0.12')
    t = a - (1 - a) / 5
    assert u == R('.36') and t == R('.376')
    assert score(n, 1, u) == score(n, 1, t) == earlier(n, 1, u) == 0
    assert earlier(n, 1, t) == R('.0044') and certificate(n, 1, t) == R('.008')
    print("Third row of Table 1", u, t, earlier(n, 1, t), certificate(n, 1, t))
    c = 0
    for n in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
        for h in range(1, (n + 1) // 2):
            cut = R(h + 1, n) - R(h, n * n)
            for y in [R(i, 100) for i in range(101)] + [cut, R(h + 1, n)]:
                f, g, w = score(n, h, y), earlier(n, h, y), certificate(n, h, y)
                assert 0 <= f <= g <= w
                assert (g > f) == (y > cut) == (w > f)
                c += 1
    print(c, 'scalar comparisons including thresholds')
    c = 0
    for n in [3, 5, 7]:
        for ps in product([R(0), R(1, 3), R(1)], repeat=n):
            # Conditional mass of two accepting distinct answers.
            mass = (sum(ps)**2 - sum(p * p for p in ps)) / n**2
            q = sum(ps) / n
            lower = max((2 * k * n * q - k * (k + 1)) / n**2 for k in range(n))
            assert mass >= lower >= q * pos(q - R(1, n))
            c += 1
    print(c, 'finite conditional-probability vectors')


if __name__ == '__main__':
    check()
