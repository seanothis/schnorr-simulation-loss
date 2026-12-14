"""Recompute the four exact table rows and their supporting lines.
This check concerns rational arithmetic only. TableMinima.lean supplies the
mixture construction and IsLeast statements in the typed model.
"""
from fractions import Fraction as R
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")


def positive(x):
    return max(R(), x)


def value(s, w):
    # Evaluate the one-mark recurrence directly, including w > 1.
    v = positive(1 - w)
    hit = positive(1 - w / 5) / 5
    for _ in range(s):
        v += positive(hit - v) / 2
    return v


def exposed(s, lo, w, hi):
    assert lo < w < hi
    a, b, c = (value(s, t) for t in (lo, w, hi))
    y = (a - c) / (hi - lo)
    x = a + lo * y
    assert x - w * y == b
    return (x, y)


def mix(a, b, r):
    assert 0 <= r <= 1
    return tuple((1 - r) * u + r * v for u, v in zip(a, b))


def F(t):
    return t * positive(t / 2 - R(1, 5))


def G(t):
    v = positive((5 * t - 1) / 4)
    return v * positive(v - R(1, 5))


tau = R(5, 6)
W = (R(1), R(1))
U = exposed(1, R(1), R(2), R(5))
m = {s: exposed(s, tau, R(9, 10), R(1)) for s in (1, 2)}
assert U == (R(1, 10), R(1, 50)) and m[1] == (R(3, 5), R(13, 25)) and m[2] == (R(2, 5), R(7, 25))
assert W[0] == value(0, R(0)) and W[0] - tau * W[1] == value(0, tau)
print('U, M1, M2 and W agree with the recurrence.')
rows = [
    (1, mix(m[1], W, R(1, 2))),
    (2, mix(m[2], W, R(1, 12))),
    (2, mix(m[2], W, R(2, 15))),
    (1, mix(U, m[1], R(4, 5))),
]
expect = """1 0.80 0.08 0.72 0.76 0.76 0.1152 0.1368 0.2925 0.35
2 0.45 0.12 0.33 0.34 0.34 0 0 0 0
2 0.48 0.12 0.36 0.376 0.376 0 0 0 0.0044
1 0.50 0.08 0.42 0.40 0.42 0.0042 0 0.020625 0.0125""".splitlines()
if len(sys.argv) > 2:
    raise SystemExit("Usage: python3 checks/check_table.py [paper/main.tex]")
paper = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parents[1] / "paper/main.tex"
if not paper.is_file():
    raise FileNotFoundError("Expected the paper source at " + str(paper))
tex = paper.read_text(encoding="utf-8")
assert tex.count(r'\label{tab:scalar}') == 1, "Expected exactly one Table 1 label"
section = tex.split(r'\label{tab:scalar}')[1].split(r'\end{table}')[0]
assert section.count(r'\midrule') == section.count(r'\bottomrule') == 1
body = section.split(r'\midrule')[1].split(r'\bottomrule')[0]
fields = [[entry.strip() for entry in row.split('&')] for row in body.split(r'\\') if row.strip()]
assert len(fields) == len(rows) == len(expect) == 4
assert fields == [row.split() for row in expect], "Table 1 in the paper differs from the checked values"

for i, (s, (x, y)) in enumerate(rows):
    L = value(s, R(1))
    a = positive(x - L)
    b = positive((x - value(s, tau)) / tau)
    assert y == max(a, b)
    actual = (s, x, L, a, b, y, F(a), F(b), G(a), G(b))
    assert tuple(map(R, expect[i].split())) == actual
    print('Row', i + 1, 's', s, 'x', x, 'y', y, 'G with fallback at the minimum', R(1, 5) + R(4, 5) * G(y))
    if i == 2:
        assert R(1, 5) + R(4, 5) * G(y) == R('0.20352')
        assert max((2 * k * 5 * positive((5 * y - 1) / 4) - k * (k + 1)) / 25 for k in range(5)) == R('0.008')
print('40 table entries passed. Solver probabilities and attainment require separate arguments.')
