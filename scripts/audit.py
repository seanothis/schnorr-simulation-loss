"""Import all local modules together and audit transitive axioms."""
import subprocess,sys,csv,os,re
from pathlib import Path
assert __debug__
P=Path
proof=P(sys.argv[1]).resolve()
out=P(sys.argv[2]).resolve()
out.mkdir(exist_ok=True,parents=True)
modules=sorted(f.stem for f in (proof/'lean').glob('*.lean'))
assert len(modules)==len(set(modules))==71 and all(re.fullmatch(r'[A-Za-z0-9]+',m) for m in modules)
index=list(csv.DictReader((proof/'evidence/all-axioms.tsv').open(),delimiter='\t'))
source=''.join('import '+m+'\n' for m in modules)+'''
import Lean.Util.CollectAxioms
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List Name := [MODULES]
  let e ← getEnv
  for m in mods do
    let some j := e.getModuleIdx? m | throwError "absent {m}"
    for c in e.header.moduleData[j.toNat]!.constants do
      match c with
      | .axiomInfo _ => throwError "direct axiom {m} {c.name}"
      | .thmInfo _ =>
        let a ← Lean.collectAxioms c.name
        IO.println s!"THEOREM|{m}|{c.name}|{a}"
      | _ => pure ()
'''.replace('MODULES',', '.join(chr(96)+m for m in modules))
# Compare the actual selected declarations, even those defined by dependencies.
source+=''.join('#print axioms '+r['declaration']+'\n' for r in index)
(out/'AuditAll.lean').write_text(source)
with (out/'AuditAll.log').open('w') as stream:
 subprocess.run(['lean','-j1','-DwarningAsError=true','AuditAll.lean'],cwd=out,stdout=stream,stderr=subprocess.STDOUT,check=True)
rows=re.sub(r',\n\s+', ', ',(out/'AuditAll.log').read_text()).splitlines()
thm=[row.split('|') for row in rows if row.startswith('THEOREM|')]
named=[row for row in rows if not row.startswith('THEOREM|')]
assert len(named)==len(index)==318,(len(named),named[:2])
def deps(s):return set(filter(None,s.replace(' ','').split(',')))
for row,r in zip(named,index):
 m=re.fullmatch(r"'(.+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)",row)
 assert m and m[1]==r['declaration'] and deps(m[2] or '')==deps(r['transitive_axioms']),(r,row)
print('All 318 named axiom lists match, including imported declarations.')
standard={'propext','Quot.sound','Classical.choice'}
native='Taproot.Secp256k1.n_smul_G._native.native_decide.ax_1_1'
other=set()
for tag,mod,name,axs in thm:
 assert axs.startswith('#[') and axs.endswith(']')
 extra=deps(axs[2:-1])-standard
 if extra:
  assert extra=={native},(mod,name,extra)
  other.add((mod,name))
print('71 modules imported together. No local axiom declarations.')
print(len(thm),'local theorem entries,',len({r[2] for r in thm}),'distinct names.')
assert len(thm)==926 and len({r[2] for r in thm})==911
expected={r['declaration'] for r in index if native in r['transitive_axioms']}
assert len(other)==5 and len(expected)==6
assert expected=={n for m,n in other} | {'Taproot.Secp256k1.n_smul_G'}
print(len(other),'distinct local module/name pairs with the native dependency:')
for m,n in sorted(other):print(m,n)
print('All other theorem entries have only standard dependencies. This is a transitive axiom audit, separate from kernel replay.')
