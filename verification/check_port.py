"""Verify the source adaptation against a user-supplied copy of the upstream proof.

This optional check does not need network access. The regular Lean replay checks
the included files directly.
"""
from pathlib import Path
import sys
import hashlib
import re
if len(sys.argv)!=2:
    raise SystemExit('Run python3 check_port.py /path/to/Green84.green_84.variants.bbmst.lean')
raw = Path(sys.argv[1]).read_bytes()
expected='37e7cee6e7ccbd9e2b56636062598f932a05492e75b744fcdf67641f35bd0fbb'
if hashlib.sha256(raw).hexdigest()!=expected:
    raise ValueError('input differs from the pinned upstream proof')
s=raw.decode().replace('import FormalConjectures.GreensOpenProblems.«84»','''-- Locally adapted from open-math-agents PR 3834 (commit 22725d2606ffd73f0208ed4d1039dbb8217b7358).
-- Changes for the Newman proof: use a local sign sum instead of FormalConjectures,
-- expose Bounds, and give the final theorem an explicit type and a new name.''')
s=s.replace('open Finset Filter Green84','''open Finset Filter
noncomputable def signPoly {n : ℕ} (ε : Fin (n+1) → ℤ) (z : ℂ) : ℂ :=
  ∑ i, (ε i:ℂ) * z ^ i.val''').replace('private def Bounds (n : ℕ) (l u : ℝ)', 'def Bounds (n : ℕ) (l u : ℝ)')
s=s.replace('theorem OMA.solution : type_of% @Green84.green_84.variants.bbmst := by','''theorem OMA.bbmst : ∃ δ Δ : ℝ, 0 < δ ∧ δ < Δ ∧ ∀ n : ℕ, 2 ≤ n → Bounds n δ Δ := by''')
s+='\n#print axioms OMA.bbmst\n'
s=s.replace('Finset.prod_le_prod (fun _i _hi ↦ heta)','Finset.prod_le_prod₀ (fun _i _hi ↦ heta)')
for a,b in [('push_neg','push Not'),('if_pos','ite_eq_left'),('if_neg','ite_eq_right'),('dif_pos','dite_eq_left'),('dif_neg','dite_eq_right')]:
 s=re.sub(r'\b'+a+r'\b',b,s)
lines=s.splitlines(True)
pre=lines[:52]
def L(a,b):return ''.join(lines[a-1:b])
names=['FlatCore','FlatCosine','FlatKernel','FlatSigns']
bounds=[53,3830,6958,10516,len(lines)+1]
opens=[281,2022,2151,2310,2668,3062,3383,3827,7137,7594,8971,9221]
for i,(l,r) in enumerate(zip(bounds,bounds[1:])):
 out=''.join(pre).replace('-- expose Bounds, and give the final theorem an explicit type and a new name.', '''-- expose Bounds, and give the final theorem an explicit type and a new name.
-- Split into four modules for bounded memory, with Mathlib 4.35 compatibility edits.''')
 if i>0:out=out.replace('import Mathlib','import '+names[i-1])
 out+=''.join(L(k,k) for k in opens if k<l)+'\n'
 body=L(l,r-1)
 if i<3:
  tail=L(r,len(lines))
  for definition in re.finditer(r'^private (?:noncomputable )?(?:def|theorem|lemma|abbrev|structure) ([\w\']+)',body,re.M):
   name=definition[1]
   if re.search(r'\b'+name+r'\b',tail):
    print(names[i], 'exposes formerly private declaration', name)
    body=body.replace(definition[0],definition[0][len('private '):])
 out+=body
 if i<3:out+='\nend Erdos228\n'
 path = Path(__file__).resolve().parents[1] / 'lean-standalone' / (names[i]+'.lean')
 from module_port import to_module
 if path.read_text()!=to_module(path.stem, out):
     raise ValueError('unexpected changes in '+path.name)
 print(path.name,'matches the documented adaptation')
