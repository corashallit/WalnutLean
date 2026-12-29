#!/usr/bin/env python3
"""Compare proofs of two MO 452473 lemmas in isolation or in the full proof.

Run inside 'lake env' in Mathlib v4.33.1. See docs/Benchmarks.md for imports.
No Mathlib code goes into the main package.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import urllib.request

from bundle import ROOT, TARGETS, bundle, collect, scoped
from measure import measured

PIN = 'f537c7366455f001640139997240a251744a4a48'
URL = f'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{PIN}'
DIGEST = {
    'proofs': 'd1d927ecfe0c9e848013f17faa8eccd442d4eaab614804f89e42bcf4723ec8b0',
    'statements': '379efb2536cf242e5609c7d27f59a2ae3900926a442b558f9ced1dbb7d34f3b3',
}
FIELDS = {
    'overlap': [(77, 98), (116, 164)],
    'recurrence': [(77, 115), (202, 229)],
    'both': [(77, 164), (202, 229)],
    # The complete solution also uses tm_even and tm_odd in its last step.
    'full': [(93, 164), (202, 229)],
}
IMPORTS = 'import Mathlib.Data.Fintype.Card\nimport Mathlib.Data.Nat.Basic\nimport Mathlib.Tactic.Conv\nimport Mathlib.Tactic.Ring'
FULL_IMPORTS = """import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Push
import Mathlib.Tactic.Convert"""


def source(directory, part):
    fn = f'{part}/mo-452473.lean'
    if directory:
        data = (directory / fn).read_bytes()
    else:
        with urllib.request.urlopen(URL+'/'+fn, timeout=30) as resp:
            data = resp.read()
    if hashlib.sha256(data).hexdigest() != DIGEST[part]:
        raise ValueError(f'{fn} differs from commit {PIN}')
    return data.decode().splitlines()


def rows(lines, start, stop):
    return '\n'.join(lines[start-1:stop]).strip()


def statements(proof, name):
    # Reuse the upstream header verbatim and instantiate it with our theorem.
    parts = []
    for which, start, end, theorem, args in [
        ('overlap', 116, 117, 'Examples.Overlap.tm_overlap', 'p hp m'),
        ('recurrence', 202, 204, 'Examples.Recurrence.tm_occurrence', 'k₀ len'),
    ]:
        if name not in (which, 'both'):
            continue
        header = rows(proof, start, end).split(' := by')[0]
        header = re.sub(r'^private theorem \w+', 'example', header)
        parts.append(f'{header} :=\n  {theorem} {args}')
    return '\n\n'.join(parts)


def with_carries(home):
    """Regenerate the two data modules, leaving their consumers unchanged."""
    from benchmark import CASES
    from walnutlean.generate import Plan, Sequence
    words = {'T': Sequence.load(home/'Word Automata Library/T.txt')}
    data = {}
    for name in ('Overlap', 'Recurrence'):
        module = 'Examples.'+name+'Data'
        plan = Plan(CASES[name][0], carry=True)
        plan.run(home, words)
        data[module] = plan.lean(module, words, strategy='auto')
    return data


def full_cases(proofs, decls, replacements=None):
    """Use the original definitions and the entire original target type.

    Inline the type of main so we never need to import the problem file's
    placeholder proof. Keep all downstream arguments exactly as written.
    """
    definitions, statement = '\n'.join(decls).split('theorem main :')
    definitions = definitions[definitions.index('namespace OMA.S_'):
                              definitions.index('/-- Main theorem')].rstrip()
    definitions += '\n\nend OMA.S_mo_452473'
    goal = statement.split(' := by')[0]
    tm = rows(decls, 43, 47).replace('ℕ', 'Nat')
    for variant in ('hand', 'package', 'single'):
        imports = IMPORTS + '\n' + FULL_IMPORTS
        if variant == 'hand':
            body = '\n'.join(proofs[2:])
        else:
            targets = TARGETS['both']
            if replacements:
                targets = ('WalnutLean.Carry', *targets)
            modules = collect(targets)
            if variant == 'package':
                imports += '\nimport WalnutLean'
                if replacements:
                    imports += '\nimport WalnutLean.Carry'
                modules = [(mod, s) for mod, s in modules if mod.startswith('Examples.')]
            if replacements:
                modules = [(mod, replacements[mod].split('\n\n', 1)[1].strip()
                            if mod in replacements else s) for mod, s in modules]
            code = '\n\n'.join(scoped(s) for _, s in modules)
            if code.count(tm) != 1:
                raise ValueError('the Thue–Morse definitions must match')
            code = code.replace(tm, '')
            untouched = [line for i, line in enumerate(proofs, 1)
                         if i > 2 and not any(a <= i <= b for a, b in FIELDS['full'])]
            body = ('open OMA.S_mo_452473\n\n' + code +
                    '\n\nopen Examples.Overlap Examples.Recurrence\n\n' + '\n'.join(untouched))
        body = body.replace(' : type_of% @OMA.S_mo_452473.main', ' :'+goal)
        result = imports+'\n\n'+definitions+'\n\n'+body+'\n\n#print axioms OMA.solution\n'
        if 'sorry' in result or 'theorem OMA.solution :'+goal not in result:
            raise ValueError('expected the complete solution and exact target')
        yield variant, result


def cases(proofs, decls, name):
    if name == 'full':
        yield from full_cases(proofs, decls)
        return
    # The definition has a single, identical spelling in both benchmarks.
    tm = rows(decls, 43, 47)
    local = rows((ROOT/'Examples/ThueMorseDef.lean').read_text().splitlines(), 1, 1000)
    local = local[local.index('def thueMorse'):].split('\n\n')[0]
    if local != tm.replace('ℕ', 'Nat'):
        raise ValueError('the Thue–Morse definitions must match')
    body = '\n\n'.join(rows(proofs, *s) for s in FIELDS[name])
    hand = IMPORTS+'\n\n'+tm+'\n\n'+body+'\n'
    checks = '\n\nopen Examples.ThueMorse\n\n'+statements(proofs, name)+'\n'
    aut = bundle(TARGETS[name], IMPORTS).replace(local, tm)
    modules = collect(TARGETS[name])
    warm = IMPORTS+'\nimport WalnutLean\n\n'+'\n\n'.join(
        scoped(text) for mod, text in modules if mod.startswith('Examples.'))
    variants = {
        'hand': hand,
        'package': warm.replace(local, tm)+checks,
        'single': aut+checks,
    }
    audits = []
    if name in ('overlap', 'both'):
        audits.append(('tm_overlap', 'Examples.Overlap.tm_overlap'))
    if name in ('recurrence', 'both'):
        audits.append(('tm_occurrence', 'Examples.Recurrence.tm_occurrence'))
    for variant, text in variants.items():
        text += '\n'+'\n'.join('#print axioms '+pair[variant != 'hand'] for pair in audits)+'\n'
        yield variant, text


def sizes(proofs, name):
    def size(text):
        return {'nonblank_lines': sum(bool(l.strip()) for l in text.splitlines()),
                'bytes': len(text.encode())}

    result = {'hand': size('\n\n'.join(rows(proofs, *s) for s in FIELDS[name]))}
    if name == 'full':
        name = 'both'
    queries, generated = [], []
    for mod, code in collect(TARGETS[name]):
        if not mod.startswith('Examples.') or mod == 'Examples.ThueMorseDef':
            continue
        if mod.endswith('Data'):
            queries.append(re.search(r'^-- Query: (.+)$', code, re.M).group(1))
            generated.append((ROOT/(mod.replace('.', '/')+'.lean')).read_text())
        else:
            first = '\nabbrev IsParity' if mod == 'Examples.ThueMorse' else '\ntheorem '
            result[mod] = size(code[code.index(first):code.index('\nend Examples.')].strip())
    result['queries'] = size('\n'.join(queries))
    result['generated'] = size(''.join(generated))
    result['example_with_checker'] = size(bundle(TARGETS[name]))
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    src = p.add_mutually_exclusive_group(required=True)
    src.add_argument('--baseline', type=Path, help='checkout containing proofs/ and statements/')
    src.add_argument('--fetch', action='store_true', help='read the two pinned, hash-checked files')
    p.add_argument('--dir', type=Path, default=ROOT/'build/compare')
    p.add_argument('--case', choices=FIELDS, default='both')
    p.add_argument('--carry', type=Path, metavar='WALNUT',
                   help='regenerate both proofs with carry and auto in the full example')
    p.add_argument('--emit-only', action='store_true')
    p.add_argument('--runs', type=int, default=1)
    args = p.parse_args()
    if args.runs < 1:
        p.error('expected at least one run')
    sources = [source(args.baseline, x) for x in ('proofs', 'statements')]
    args.dir.mkdir(exist_ok=True, parents=True)
    if args.carry and args.case != 'full':
        p.error('use --case full with --carry')
    counts = sizes(sources[0], args.case)
    if args.carry:
        data = with_carries(args.carry)
        raw = ''.join(data.values())
        counts['generated'] = {'bytes': len(raw.encode()),
                               'nonblank_lines': sum(bool(l.strip()) for l in raw.splitlines())}
        del counts['example_with_checker']
        variants = full_cases(*sources, data)
    else:
        variants = cases(*sources, args.case)
    print(json.dumps(counts), flush=True)
    paths = []
    for key, code in variants:
        f = args.dir / f'{args.case}_{key}.lean'
        f.write_text(code)
        paths.append(f.resolve())
        print(f'{f}: {len(code.encode())} bytes', flush=True)
    if args.emit_only:
        return
    search = str(ROOT/'.lake/build/lib/lean')
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([search, os.environ.get('LEAN_PATH', '')]))
    for r in range(args.runs):
        for path in paths[r % 3:] + paths[:r % 3]:
            log = path.with_suffix('.log')
            with log.open('w') as out:
                try:
                    timing = measured(['lean', '-j1', str(path)], env=env, stdout=out)
                except RuntimeError:
                    print(log.read_text()[-2000:], file=sys.stderr)
                    raise
            results = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log.read_text())
            axioms = {x.strip() for result in results for x in result.split(',')}
            if not results or axioms - {'propext', 'Quot.sound', 'Classical.choice'}:
                raise RuntimeError(log.read_text()[-1000:])
            print(json.dumps(dict(name=path.name, exit=0, **timing)), flush=True)


if __name__ == '__main__':
    main()
