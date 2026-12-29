#!/usr/bin/env python3
"""Three independent measurements for docs/Scale.md.

solve runs the original query once in stock Walnut. certificates asks for
all the intermediate machines once, then varies only the projection proof.
controls compares direct Lean with packaged and self-contained certificates
for the same theorems about the same recursive definition.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import resource
import subprocess
import tempfile
import time

from bundle import ROOT, bundle, collect, scoped
from generate import read_command
from measure import measured, stats
from walnutlean.generate import Plan, Sequence, check as reduction
from walnutlean.machines import forward
from walnutlean.parameter import Generalized
from walnutlean.render import choose, lower, pair, paths, suffix_table
from walnutlean.walnut import STRATEGIES


def report(**data):
    print(json.dumps(data), flush=True)


def predicate(k):
    return f'Ey ((y={1 << k} | y={2 << k}) & T[x]!=T[x+y])'


def solve_stats(log, result):
    if result.strip() != 'msd_2\n\n0 1\n0 -> 0\n1 -> 0':
        raise ValueError('expected the one-state true answer')
    def maximum(phase):
        return max(int(s) for s in re.findall(phase+r':\s*(\d+) states', log))
    return {'determinized_max': maximum('Determinized'),
            'minimized_max': maximum('Minimized'),
            'final_states': 1,
            'walnut_ms': int(re.findall(r'Total computation time: (\d+)ms', log)[-1])}


def solve(a):
    home = a.walnut.resolve()
    prefix = '' if a.strategy == 'SC' else f'[strategy * {a.strategy}]'
    script = f'{prefix}def q "{predicate(a.k)}"::\nexit;\n'
    dest = a.dir/f'q{a.k}{a.strategy}'
    dest.mkdir(parents=True, exist_ok=True)
    (dest/'input.wal').write_text(script)
    with tempfile.TemporaryDirectory() as tmp:
        cmd = ['java', '-Xmx2g', '-jar', str(home/'target/Walnut-all.jar'),
               f'--session-dir={tmp}', f'--home-dir={home}']
        before = time.perf_counter()
        with (dest/'log').open('w') as log:
            subprocess.run(cmd, input=script, text=True, cwd=tmp, stdout=log,
                           stderr=subprocess.STDOUT, timeout=a.timeout, check=True)
        wall = time.perf_counter()-before
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        text = (Path(tmp)/'Result/q.txt').read_text()
        (dest/'out').write_text(text)
        report(phase='solve', exponent=a.k, strategy=a.strategy, wall_s=round(wall, 3),
               **stats(usage), **solve_stats((dest/'log').read_text(), text))


def check(files, runs, trials):
    for i in range(runs):
        n = i % len(files)
        for variant, path in files[n:] + files[:n]:
            cmd = ['lean', '-j1', '-DautoImplicit=false', '-DwarningAsError=true', str(path)]
            timing = measured(cmd, cwd=ROOT, stdout=subprocess.PIPE)
            report(**trials, variant=variant, phase='lean', run=i+1, **timing)


def optimality(src, plan, k, side, graph, padding):
    """Name the actual certificate and prove its size is minimal.

    The audit has a separate timing. It reuses the data and the Boolean
    check from the original proof. Lean verifies the claimed minimum.
    """
    node = plan.root
    base = node.children[0]
    up = pair(2, forward(base.machine, node.machine))
    if side == 'prefix':
        kind, graph_type, size_pred = 'backward', 'Lower', 'PrefixSize'
        cert = lower(1, graph)
    else:
        kind, graph_type, size_pred = 'suffix', 'Suffix', 'SuffixSize'
        cert = suffix_table(1, graph)
    digits = paths(padding)
    up_ok, lo_ok = reduction(up, 'forward'), reduction(cert, kind)
    old = f'({cert})\n    {digits} {up_ok} {lo_ok}'
    if src.count(old) != 1:
        raise ValueError('audit must use the same certificate that was actually checked')
    heading = f'theorem {node.name}_spec :'
    declarations = f"""def witnessGraph : Machine.{graph_type} 1 := {cert}
def padding : List (List Bool) := {digits}

theorem valid : {base.name}.{kind} {node.name} witnessGraph padding = true :=
  {lo_ok}

theorem optimal : Examples.Separation.Minimum
    (Examples.Separation.{size_pred} {base.name}) {len(graph.nodes)} :=
  Examples.ShiftSpec.{side}_optimal
    (Examples.ShiftSpec.normalized {k} (T := wordT) (by decide +kernel) {base.name}_spec)
    valid (by decide +kernel)

"""
    return (src.replace('import WalnutLean\n', 'import WalnutLean\nimport Examples.ShiftSpec\n')
            .replace(old, f'witnessGraph padding {up_ok} valid')
            .replace(heading, declarations+heading))


def certificates(a):
    words = {'T': Sequence.load(a.walnut/'Word Automata Library/T.txt')}
    if a.generalize:
        query = f'Ax (T[x]!=T[x+{1 << a.k}] | T[x]!=T[x+{2 << a.k}])'
        job = Generalized(query)
        plan = job.plan
        strategies = ['prefix']
    else:
        query = predicate(a.k)
        plan = job = Plan(query)
        strategies = ['auto'] + (['prefix'] if a.prefix else [])
    label = f'Shift{a.k}'
    trace = a.dir/(label+('General' if a.generalize else ''))
    context = {'exponent': a.k, 'generalize': a.generalize}
    algorithm = None if a.generalize else 'Brz'
    wall = plan.run(a.walnut, words, trace, walnut_strategy=algorithm, timeout=a.timeout)
    report(**context, phase='trace', strategy=algorithm or 'SC',
           input=query, sent=plan.query, predicates=len(plan.nodes),
           states=[len(n.machine.rows) for n in plan.nodes.values()],
           wall_s=round(wall, 3), **stats(resource.getrusage(resource.RUSAGE_CHILDREN)))
    files, audits = [], []
    for strategy in strategies:
        before = resource.getrusage(resource.RUSAGE_SELF)
        start = time.perf_counter()
        src = job.lean('Examples.'+label, words, strategy=strategy)
        elapsed = time.perf_counter()-start
        usage = stats(resource.getrusage(resource.RUSAGE_SELF), before)
        path = trace/(label+strategy.title()+'.lean')
        path.write_text(src)
        files.append((strategy, path))
        if (a.k, a.generalize, strategy) in ((26, False, 'auto'), (28, True, 'prefix')):
            if query != read_command(ROOT/'Examples'/(label.lower()+'.wal')):
                raise ValueError(f'input differs for {label}')
            if path.read_bytes() != (ROOT/'Examples'/(label+'.lean')).read_bytes():
                raise ValueError(f'certificate differs for {label}')
        diag = {}
        if not a.generalize:
            # Repeat search outside the timer to report the main projection.
            source, target = plan.root.children[0].machine, plan.root.machine
            side, graph, ps = choose(source, target, strategy)
            diag = {'direction': side, 'forward': len(forward(source, target).nodes),
                    'rows': len(graph.nodes), 'live': sum(len(v) for _, v in graph.nodes),
                    'paths': len(ps), 'padding_digits': sum(map(len, ps))}
            if a.optimal:
                audit = path.with_name(path.stem+'Audit.lean')
                audit.write_text(optimality(src, plan, a.k, side, graph, ps))
                if a.k == 100 and strategy == 'auto':
                    if audit.read_bytes() != (ROOT/'Examples/Shift100.lean').read_bytes():
                        raise ValueError('optimality proof differs for Shift100')
                audits.append((strategy, audit))
        report(**context, phase='render', variant=strategy, bytes=len(src.encode()),
               wall_s=round(elapsed, 3), **usage, **diag)
    check(files, a.runs, context)
    if audits:
        check(audits, 1, {**context, 'optimality': True})


def controls(a):
    cases = {
        'shift26': ('Examples.Direct', 'Examples.ShiftUse', 'Examples.ShiftUse'),
        'characterize': ('Examples.DirectConverse', 'Examples.Distances', 'Examples.Distances'),
    }
    for theorem, (direct, module, proof) in cases.items():
        # Both versions include the same definition. Only the package
        # variant assumes any local theorem has already been compiled.
        raw = bundle((direct,))
        if theorem == 'characterize':
            raw = raw[:raw.index('theorem shift26')] + raw[raw.index('end Examples.Direct'):]
        if 'WalnutLean' in raw or raw.count('import ') != 1:
            raise ValueError('the direct proof must need only import Std')
        warm = 'import WalnutLean\n\n'+'\n\n'.join(
            scoped(text) for name, text in collect((module,)) if name.startswith('Examples.'))
        files = []
        for variant, code in (('direct', raw), ('package', warm), ('single', bundle((module,)))):
            path = a.dir/f'{theorem}_{variant}.lean'
            namespace = 'Examples.Direct' if variant == 'direct' else proof
            path.write_text(code+f'\n\n#print axioms {namespace}.{theorem}\n')
            files.append((variant, path))
            report(case=theorem, phase='source', variant=variant,
                   bytes=len(code.encode()), nonblank_lines=sum(bool(x.strip())
                                                              for x in code.splitlines()))
        check(files, a.runs, {'case': theorem})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest='mode', required=True)
    for name, function in (('solve', solve), ('certificates', certificates), ('controls', controls)):
        q = sub.add_parser(name)
        q.set_defaults(action=function)
        q.add_argument('--dir', type=Path, default=ROOT/'build/scale')
        if name != 'controls':
            q.add_argument('--walnut', type=Path, required=True)
            q.add_argument('--k', type=int, default=26, help='exponent of the first distance')
            q.add_argument('--timeout', type=int, default=180)
        if name != 'solve':
            q.add_argument('--runs', type=int, default=1)
        if name == 'solve':
            q.add_argument('--strategy', choices=STRATEGIES, default='Brz')
        if name == 'certificates':
            g = q.add_mutually_exclusive_group()
            g.add_argument('--prefix', action='store_true', help='also build the slower prefix proof')
            g.add_argument('--generalize', action='store_true', help='use the closed, fixed-shift query')
            q.add_argument('--optimal', action='store_true',
                           help='also check node optimality after building Examples.ShiftSpec')
    a = p.parse_args()
    if a.mode == 'certificates' and a.generalize and a.optimal:
        p.error('--optimal applies only to the two-distance projection')
    if getattr(a, 'runs', 1) < 1 or getattr(a, 'timeout', 1) < 1 or getattr(a, 'k', 0) < 0:
        p.error('expected positive runs and timeout, nonnegative exponent')
    a.dir = a.dir.resolve()
    a.dir.mkdir(parents=True, exist_ok=True)
    a.action(a)


if __name__ == '__main__':
    main()
