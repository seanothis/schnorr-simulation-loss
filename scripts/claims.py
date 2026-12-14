"""Verify numbered source locations in the claim map and resolve its visible names."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent.parent
tap = 'https://github.com/dni/taproot-lean/blob/f2c623b6143ec3c2c385357deefba819a251bbfe/'
vcv = 'https://github.com/Verified-zkEVM/VCVio/blob/afa6593f15e1e79ecb3cf22fc56191cecb452bb0/'
prefix = {'TableWitness':'ProjectA.Check', 'ToySupport':'ProjectA.Check',
          'TypedChecks':'ProjectA.Check','FiniteAlphabet':'ProjectA.FiniteAlphabet',
          'TableMinima':'ProjectB.Table','ScoreReview':'ScoreReview','Blind':'ProjectB.Blind'}
if not __debug__ or len(sys.argv) not in (1,3):
    sys.exit('Run with assertions. Usage: python3 scripts/claims.py [pinned_checkout output_dir]')
full = len(sys.argv) == 3
if full:
    repo = Path(sys.argv[1]).resolve()
    out = Path(sys.argv[2]).resolve()
    out.mkdir(exist_ok=True,parents=True)
s = (root/'docs/CLAIMS.md').read_text()
links = re.findall(r'\[(\d+) `([^`]+)`\]\(([^)]+\.lean)#L(\d+)\)',s)
assert len(links)==361, len(links)
visible, internal, local = set(), set(), 0
for num,name,url,anchor in links:
    assert num==anchor, (num,name,url)
    if url.startswith('../lean/'):
        f = root/'lean'/Path(url).name
        local += 1
    else:
        assert url.startswith((tap,vcv)),url
        if not full:
            continue
        if url.startswith(tap):
            f = repo / url[len(tap):]
        else:
            f = repo/'.lake/packages/VCVio'/url[len(vcv):]
    line = f.read_text().splitlines()[int(num)-1]
    short = name.split('.')[-1]
    assert re.search(r'(?:^|[. ])'+re.escape(short)+r'(?=$|[\W])',line), (f,name,num)
    if '.' not in name:
        name = prefix.get(f.stem,'ProjectB.Early')+'.'+name
    (internal if 'private ' in line else visible).add(name)
assert local==308, local
print('Claim map matches 308 local source locations, counting repeated links.')
if full:
    assert len(visible)==349 and len(internal)==6
    probe = ''.join(f'import {p.stem}\n' for p in sorted((root/'lean').glob('*.lean')))
    probe += '\n'+''.join(f'#check @{name}\n' for name in sorted(visible))
    (out/'Probe.lean').write_text(probe)
    with (out/'Probe.log').open('w') as stream:
        subprocess.run(['lean','-j1','-DwarningAsError=true','Probe.lean'],cwd=out,
                       stdout=stream,stderr=subprocess.STDOUT,check=True)
    print('53 pinned upstream links match. Lean resolved 349 distinct visible names.')
    print('6 private helpers checked at source only. No semantic equivalence is inferred.')
