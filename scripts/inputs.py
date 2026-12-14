"""Verify frozen sources, Git revisions and the modular upstream source view."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
tap = 'f2c623b6143ec3c2c385357deefba819a251bbfe'
pins = {
    'VCVio': 'afa6593f15e1e79ecb3cf22fc56191cecb452bb0',
    'mathlib': 'd13f23b723b8a846827a245b89c10fc7d3f11612',
}
modules = 'Curve BIP340 BIP340Props BIP340Security Pratt Primes Secp256k1'.split()


def require(predicate, msg):
    if not predicate:
        raise SystemExit(msg)


def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()


def git(p, *args):
    return subprocess.check_output(['git', '-C', str(p), *args], text=True).strip()


def dependencies(repo):
    require(git(repo, 'rev-parse', 'HEAD') == tap, 'Taproot pin mismatch')
    git(repo, 'diff', '--exit-code', 'HEAD', '--', 'Taproot',
        'lean-toolchain', 'lake-manifest.json', 'lakefile.toml')
    require((repo / 'lean-toolchain').read_bytes() == (here.parent / 'lean-toolchain').read_bytes(),
            'Toolchain mismatch')
    print('Taproot', tap)
    packages = json.loads((repo / 'lake-manifest.json').read_text())['packages']
    require(set(pins) <= {p['name'] for p in packages}, 'Missing pinned dependencies')
    for item in packages:
        name = item['name']
        path = repo / '.lake/packages' / name
        rev = git(path, 'rev-parse', 'HEAD')
        require((path / '.git').exists(), 'Not a checkout: ' + name)
        require(rev == item['rev'] and rev == pins.get(name, rev), 'Wrong pin for ' + name)
        git(path, 'diff', '--exit-code', 'HEAD', '--', '*.lean', 'lean-toolchain', 'lakefile.toml', 'lake-manifest.json')
        print(name, rev)


def upstream(repo, out):
    for name in modules:
        f = out / 'Taproot' / (name + '.lean')
        source = (repo / 'Taproot' / f.name).read_bytes()
        if name in ['Curve', 'Pratt']:
            first, _, rest = source.partition(b'\n')
            require(first == b'import Mathlib', 'Unexpected header')
            source = (here / 'Imports.txt').read_bytes() + rest
        require(f.read_bytes() == source, 'Unexpected upstream source ' + f.name)
        require(f.with_suffix('.olean').is_file(), 'Missing compiled upstream file ' + f.name)
        print('Taproot.' + name, digest(f))
    print('Verified seven upstream source files against the modular import recipe.')


if __name__ == '__main__':
    if len(sys.argv) > 1:
        dependencies(Path(sys.argv[1]))
    if len(sys.argv) > 2:
        upstream(Path(sys.argv[1]), Path(sys.argv[2]))
