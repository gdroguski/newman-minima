"""Check the supplied source and replay record without loading any build artifacts."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys
import tomllib
from module_port import release_source

base = Path(__file__).resolve().parent
repo = base.parent
lean = repo / 'lean-standalone'
logs = base / 'logs'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}


def require(test, label):
    if not test:
        raise ValueError(label)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def proof_record():
    modules = (lean / 'modules.txt').read_text().splitlines()
    files = {f.relative_to(lean).with_suffix('').as_posix().replace('/', '.'): f
             for f in lean.rglob('*.lean') if '.lake' not in f.relative_to(lean).parts}
    require(Counter(modules) == Counter(files.keys()), 'module inventory')
    config = tomllib.loads((lean / 'lakefile.toml').read_text())
    roots = [name for lib in config['lean_lib'] for name in lib.get('roots', [lib['name']])]
    require(Counter(roots) == Counter(modules), 'lake library roots')
    pin = json.loads((lean / 'lake-manifest.json').read_text())
    rev, = [pkg['rev'] for pkg in pin['packages'] if pkg['name'] == 'mathlib']
    require(rev == '56a005855ea17e0b0958f73ec801ae140b0a1679', 'mathlib pin')
    require((lean/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.35.0', 'Lean pin')
    deps = {}
    for i, mod in enumerate(modules):
        src = files[mod].read_text()
        require(src.startswith('module\n') and len(src.splitlines()) <= 10000 and
                not files[mod].is_symlink(), ('Lean module', mod))
        if mod == 'Challenge':
            require(len(src.encode()) <= 102400 and len(src.splitlines()) <= 1000, 'Challenge size')
            require(src.count('  sorry\n') == 12, 'statement placeholders')
            src = src.replace('  sorry\n', '\n')
        imports = set(re.findall(r'^public import ([\w.]+)$', src, re.M))
        deps[mod] = {m for m in imports if m.split('.')[0] != 'Mathlib'}
        require(deps[mod] <= set(modules[:i]), ('order', mod, deps[mod]))
        require(not re.search(r'\b(sorryAx|sorry|admit|native_decide|run_tac|run_cmd)\b|'
                              r'^\s*(axiom|unsafe|partial|initialize|macro|elab)\s', src, re.M),
                'source scan ' + mod)
    require(not deps['Challenge'], 'Challenge imports a project module')
    reached = {'Solution'}
    for mod in reversed(modules):
        if mod in reached:
            reached.update(deps[mod])
    require(reached == set(modules) - {'Challenge'}, ('unreachable', set(modules) - reached))

    current = (logs/'module-build.log').read_text().splitlines()
    require(len(current) == len(files), 'module log size')
    for line, mod in zip(current, modules, strict=True):
        digest, path = line.split(' ', 1)
        require(lean/path == files[mod] and sha(files[mod]) == digest, ('compiled source', mod))
    print(f'{len(current)} module-system source digests, independent Challenge and Solution closure')
    config = json.loads((lean/'comparator.json').read_text())
    require(config['challenge_module'] == 'Challenge' and config['solution_module'] == 'Solution', 'roots')
    require(set(config['permitted_axioms']) == allowed and not config['definition_names'], 'Comparator configuration')
    # The earlier Challenge file was renamed to Statements. The new Challenge is separate.
    old_mods = set(modules) - {'Statements'}
    release = {m: release_source(m, files['Statements' if m == 'Challenge' else m].read_text())
               for m in old_mods}
    replayed, found = [], set()
    groups = ['core/'+s for s in (
        'base/replay', 'base/degree', 'finite/algebra', 'finite/allocation',
        'finite/fourier-first', 'finite/endpoint', 'stationary', 'joins',
        'segments', 'assembly', 'profile', 'closure', 'final')]
    groups += ['five-lean', 'solution']
    ax = {}
    for name in groups:
        record = (logs / (name+'.log')).read_text()
        if name == 'core/finite/fourier-first':
            require('lean::memory_exception' in record, 'archived interrupted compile')
        else:
            require('lean::memory_exception' not in record, name)
        require(not re.search(r'sorryAx|error:|error\(lean|failed to compile', record), name)
        for digest, path in re.findall(r'^([0-9a-f]{64})  (.+\.lean)$', record, re.M):
            file = Path(path)
            mod = file.with_suffix('').as_posix().replace('/', '.') if path.startswith('Five/') else file.stem
            require(hashlib.sha256(release[mod]).hexdigest() == digest, ('source digest', mod, name))
            found.add(mod)
        replayed.extend(re.findall(r'^replaying ([\w.]+)$', record, re.M))
        for theorem, dep in re.findall(r"^'([^']+)' depends on axioms: \[(.*)\]$", record, re.M):
            items = set(dep.split(', '))
            require(items <= allowed, (theorem, items))
            ax[theorem] = items
    require(Counter(replayed) == Counter(old_mods), ('replay coverage', Counter(old_mods)-Counter(replayed)))
    require(found == old_mods, ('digest coverage', set(modules)-found))
    targets = (lean/'theorems.txt').read_text().splitlines()
    require(len(targets) == len(set(targets)) == 12, 'public theorem inventory')
    require(targets == config['theorem_names'], 'Comparator targets')
    solution_log = (logs/'module-solution.log').read_text()
    for full in targets:
        require(("'"+full+"' depends on axioms: [propext, Classical.choice, Quot.sound]") in solution_log, full)
        name = full.split('.')[-1]
        require(ax[full] == allowed, (full, ax[full]))
        require(f'example : Challenge.{name} := {name}' in files['Solution'].read_text(), name)
        require(f'def {name} : Prop' in files['Statements'].read_text(), name)
        require(f'theorem {name}' in files['Challenge'].read_text(), name)
        require(f'lean: {full}\n' in (lean/'formalization.yaml').read_text(), name)
    exp = (logs / 'export.log').read_text()
    for digest, path in re.findall(r'^([0-9a-f]{64})  (.+)$', exp, re.M):
        require(sha(lean/path) == digest, ('export input', path))
    proofs = re.search(r'^Proofs present: (.+)$', exp, re.M).group(1).split(', ')
    require(set(targets) <= set(proofs), 'export coverage')
    require(set(re.search(r'^Axiom records: (.+)$', exp, re.M).group(1).split(', ')) == allowed, 'export axioms')
    require('Final proof export passed.' in exp, 'export interrupted')
    size = int(re.search(r'con-ron: accepted (\d+) declarations \(--verified\)', exp).group(1))
    print(f'v1.0.0 reconstruction, {len(old_mods)} modules in import order, {len(found)} matching source hashes, '
          f'{len(replayed)} leanchecker replays')
    print(f'{len(targets)} public targets, independent statement file, standard Lean axioms only')
    print(f'v1.0.0 export of {len(proofs)} named proofs, {size} declarations accepted by con-ron --verified')
    cmp = (logs / 'comparison.log').read_text()
    for digest, path in re.findall(r'^([0-9a-f]{64})  (.+)$', cmp, re.M):
        require(sha(lean/path) == digest, ('comparator input', path))
    require(set(re.search(r'^Proofs present: (.+)$', cmp, re.M).group(1).split(', ')) == set(targets), 'comparator export')
    for message in ('con-ron: accepted 56710 declarations (--verified)', 'nanoda kernel accepts the solution',
                    'Lean default kernel accepts the solution', 'Your solution is okay!', 'Comparison complete.'):
        require(message in cmp, ('comparison', message))
    print('Module port comparison passed locally for all 12 results. See the log for the macOS sandbox limitation.')


def witness_table():
    sys.path.insert(0, str(base/'five'))
    import check
    tex = (repo/'paper/newman_minima.tex').read_text()
    body = tex.split(r'\label{tab:cases}')[1].split(r'\bottomrule')[0]
    rows = [s for s in body.splitlines() if s.startswith('$') and s[1].isdigit()]
    want = []
    for t in sorted(check.reduced()):
        _, q, j, (p, l, _) = check.first((0, *t))
        want.append(' & '.join('$'+str(v)+'$' for v in [*t, f'{2*j}/{q}', tuple(p[:2]), tuple(l)]) + r' \\')
    require(len(want) == 23 and rows == want, 'manuscript witness table')
    print('All 23 rows of the manuscript agree with the exact cancellation certificates.')


if __name__ == '__main__':
    proof_record()
    witness_table()
