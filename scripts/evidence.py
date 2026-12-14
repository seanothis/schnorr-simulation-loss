"""Sanity-check the saved records, without loading Lean or any dependencies."""
import csv
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Assertions required")
root = Path(__file__).resolve().parent.parent
e = root / 'evidence'
modules = {p.stem for p in (root/'lean').glob('*.lean')}
assert len(modules) == 71
assert len(list((root/'lean').rglob('*.lean'))) == 71
assert {Path(line.split()[1]).stem for line in (e/'sources.sha256').read_text().splitlines()} == modules
lines = (e/'compile.log').read_text().splitlines()
assert len(lines) == 72 and lines[-1].endswith(' COMPLETE 71')
seen = set()
for line in lines[:-1]:
    _, verb, name, duration = line.split()
    assert verb == 'compile' and name in modules and name not in seen and float(duration) >= 0
    deps = set(re.findall(r'^import (\w+)', (root/'lean'/(name+'.lean')).read_text(), re.M))
    assert deps & modules <= seen
    seen.add(name)
assert seen == modules
upstream = {'Taproot.' + name for name in
            'Curve BIP340 BIP340Props BIP340Security Pratt Primes Secp256k1'.split()}
for filename, expected in [('replay.log', modules), ('upstream.log', upstream)]:
    lines = (e/filename).read_text().splitlines()
    assert lines[-1] == f'COMPLETE {len(expected)}'
    assert sorted(lines[:-1]) == sorted('replaying ' + name for name in expected)
assert 'version 4.34.1,' in (e/'toolchain.log').read_text()
assert {s.split()[0] for s in (e/'inputs.log').read_text().splitlines()
        if s.startswith('Taproot.')} == upstream
with (e/'all-axioms.tsv').open() as stream:
    index = list(csv.DictReader(stream, delimiter='\t'))
assert len(index) == len({row['declaration'] for row in index}) == 318
standard = {'Classical.choice', 'propext', 'Quot.sound'}
native = 'Taproot.Secp256k1.n_smul_G._native.native_decide.ax_1_1'
def parse(s):
    return set(filter(None, s.replace(' ', '').split(',')))
def test(row):
    ns = parse(row['transitive_axioms'])
    assert row['module'] in modules and ns <= standard | {native}
    return native in ns
extra = {row['declaration'] for row in index if test(row)}
assert len(extra) == 6 and 'Taproot.Secp256k1.n_smul_G' in extra
rows = re.sub(r',\n\s+', ', ', (e/'AuditAll.log').read_text()).splitlines()
theorems = [line.split('|') for line in rows if line.startswith('THEOREM|')]
named = [line for line in rows if not line.startswith('THEOREM|')]
for line, row in zip(named, index, strict=True):
    match = re.fullmatch(r"'(.+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
    assert match and match[1] == row['declaration']
    assert parse(match[2] or '') == parse(row['transitive_axioms'])
assert len(theorems) == 926 and len({t[2] for t in theorems}) == 911
local = set()
for tag, mod, name, raw in theorems:
    assert mod in modules and raw.startswith('#[') and raw.endswith(']')
    ns = parse(raw[2:-1])
    assert ns <= standard | {native}
    if native in ns:
        local.add((mod, name))
assert len(local) == 5 and {n for m, n in local} == extra - {'Taproot.Secp256k1.n_smul_G'}
print('Saved evidence agrees for 71 local modules, 7 modular imports and 318 named reports.')
print('926 theorem entries, 911 distinct names. 5 local results use the upstream native computation.')
print('This consistency check did not run Lean.')
