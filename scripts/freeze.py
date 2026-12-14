"""Verify the frozen mathematical text, references and Lean source bytes."""
import hashlib
from pathlib import Path
import sys

root = Path(__file__).resolve().parent.parent

def projection(data):
    # Skip only the preprint front matter and non-scientific availability declarations.
    first, end, appendix = (b'\\begingroup\\small\n\\noindent\\textbf{Abstract.}',
                            b'\\section*{Availability and declarations}', b'\\appendix\n')
    a, b, c = data.index(first), data.index(end), data.index(appendix)
    if not a < b < c or any(data.count(key) != 1 for key in (first, end, appendix)):
        sys.exit('Unexpected manuscript structure')
    return data[a:b] + data[c:]

def digest(data):
    return hashlib.sha256(data).hexdigest()

if __name__ == '__main__':
    expected = dict(line.split() for line in (root/'evidence/freeze.txt').read_text().splitlines())
    hashes = (root/'evidence/sources.sha256').read_text().splitlines()
    if (len(hashes) != 71 or len(list((root/'lean').rglob('*.lean'))) != 71
            or len({s.split()[1] for s in hashes}) != 71):
        sys.exit('Unexpected module inventory')
    for line in hashes:
        sha, name = line.split()
        if digest((root/name).read_bytes()) != sha:
            sys.exit('Changed module ' + name)
    actual = {'manuscript-projection': digest(projection((root/'paper/main.tex').read_bytes()))}
    for path in ('paper/main.tex', 'paper/refs.bib', 'paper/main.bbl', 'evidence/sources.sha256',
                 'scripts/Imports.txt','lean-toolchain','evidence/all-axioms.tsv'):
        actual[path] = digest((root/path).read_bytes())
    if actual != expected:
        sys.exit('Mathematical freeze mismatch')
    print('Mathematical text, references, import recipe, named profiles and 71 Lean sources match.')
