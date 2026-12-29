#!/usr/bin/env python3
"""Run Walnut and emit a Lean proof. No Lean installation is needed to generate."""

import argparse
from pathlib import Path
import re
import sys

from bundle import standalone
from walnutlean.generate import Plan, Sequence
from walnutlean.parameter import Generalized
from walnutlean.walnut import STRATEGIES


def read_command(path):
    """Read exactly one named definition in the supported Walnut fragment."""
    statement = path.read_text()
    m = re.fullmatch(r'\s*def\s+([A-Za-z][A-Za-z0-9]*)\s+"([^"]+)"\s*[:;]\s*', statement)
    if not m:
        raise ValueError('expected a single Walnut def command ending in : or ;')
    return m.group(2)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    src = p.add_mutually_exclusive_group(required=True)
    src.add_argument('query', nargs='?', help='predicate over natural numbers')
    src.add_argument('--command', type=Path, help='file containing one Walnut def command')
    p.add_argument('--walnut', type=Path, required=True, help='built Walnut checkout')
    p.add_argument('--walnut-strategy', choices=STRATEGIES,
                   help='Walnut determinization strategy, independent of --projection')
    p.add_argument('--timeout', type=int, default=180, help='Walnut timeout in seconds')
    p.add_argument('--word', action='append', default=[], metavar='NAME[=PATH]',
                   help='use an msd_2 sequence from Walnut or a local text file')
    p.add_argument('--namespace', default='Demo')
    p.add_argument('--output', '-o', type=Path, help='write Lean here instead of stdout')
    p.add_argument('--keep', type=Path, help='save Walnut commands, log and result files')
    p.add_argument('--standalone', action='store_true',
                   help='include the checker so the recipient only needs Lean')
    p.add_argument('--miniscope', action='store_true',
                   help='push existential quantifiers past independent conjuncts, '
                        'then prove the original statement in Lean')
    p.add_argument('--carry', action='store_true',
                   help='compare letters at short sums directly with a carry certificate')
    p.add_argument('--generalize', action='store_true',
                   help='replace a common factor of additive literals by a free parameter, '
                        'then specialize the proof back to the given closed sentence')
    p.add_argument('--projection', choices=('prefix', 'suffix', 'auto'), default='prefix',
                   help='certificate search direction for existential quantifiers')
    a = p.parse_args()
    try:
        words = {}
        for spec in a.word:
            name, sep, path = spec.partition('=')
            if name in words or not re.fullmatch(r'[A-Z][A-Za-z0-9]*', name):
                p.error(f'bad or duplicate sequence name {name!r}')
            src = Path(path) if sep else a.walnut / 'Word Automata Library' / (name+'.txt')
            words[name] = Sequence.load(src)
        query = read_command(a.command) if a.command else a.query
        job = (Generalized if a.generalize else Plan)(query, miniscope=a.miniscope, carry=a.carry)
        plan = job.plan if a.generalize else job
        if a.timeout <= 0:
            p.error('expected a positive --timeout')
        seconds = plan.run(a.walnut, words, keep=a.keep, walnut_strategy=a.walnut_strategy,
                           timeout=a.timeout)
        proof = job.lean(a.namespace, words, strategy=a.projection)
        if a.standalone:
            theorem = 'query' if a.generalize or len(plan.root.machine.rows) == 1 else 'query_spec'
            proof = standalone(proof, f'{a.namespace}.{theorem}')
        print(f'Walnut took {seconds:.2f}s for {len(plan.nodes)} predicates.', file=sys.stderr)
        if a.output:
            a.output.write_text(proof, encoding='utf-8')
        else:
            sys.stdout.write(proof)
    except (OSError, ValueError, RuntimeError) as e:
        p.error(str(e))


if __name__ == '__main__':
    main()
