"""Forward leanexport records unchanged, checking the presence of the specified proofs."""
import hashlib
import json
import sys
from collections import Counter

required = set(sys.argv[1:])
if not required:
    raise SystemExit('Provide the required Lean theorem names')
names = {0: ''}
proofs = Counter()
axioms = set()
digest = hashlib.sha256()
for row, raw in enumerate(sys.stdin.buffer, 1):
    digest.update(raw)
    if any(key in raw for key in [b'"in":', b'"thm":', b'"axiom":']):
        obj = json.loads(raw)
        if 'in' in obj:
            node = obj.get('str') or obj['num']
            parent = names[node['pre']]
            last = node['str'] if 'str' in node else str(node['i'])
            names[obj['in']] = (parent + '.' if parent else '') + last
        if 'axiom' in obj:
            axioms.add(names[obj['axiom']['name']])
        if 'thm' in obj:
            record = obj['thm']
            label = names[record['name']]
            if label in required:
                if not {'type','value'} <= record.keys():
                    raise RuntimeError('No type or proof for ' + label)
                proofs[label] += 1
    sys.stdout.buffer.write(raw)
if proofs != Counter(required):
    raise RuntimeError(f'Missing or duplicate declarations: {proofs} against {required}')
if axioms - {'propext','Classical.choice','Quot.sound'}:
    raise RuntimeError(f'Additional axioms: {axioms}')
print('Proofs present:', ', '.join(sorted(proofs)), file=sys.stderr)
print('Axiom records:', ', '.join(sorted(axioms)), file=sys.stderr)
print('Quotient primitives are separate records.', file=sys.stderr)
print('Records:', row, 'SHA256:', digest.hexdigest(), file=sys.stderr)
