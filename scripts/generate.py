#!/usr/bin/env python3
"""Run Walnut and emit a Lean proof. No Lean installation is needed to generate."""

import argparse
from pathlib import Path
import re
import sys

from bundle import standalone
from walnutlean.generate import Plan, Sequence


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
    p.add_argument('--word', action='append', default=[], metavar='NAME[=PATH]',
                   help='use an msd_2 sequence from Walnut or a local text file')
    p.add_argument('--namespace', default='Demo')
    p.add_argument('--output', '-o', type=Path, help='write Lean here instead of stdout')
    p.add_argument('--keep', type=Path, help='save Walnut commands, log and result files')
    p.add_argument('--standalone', action='store_true',
                   help='include the checker so the recipient only needs Lean')
    a = p.parse_args()
    try:
        words = {}
        for spec in a.word:
            name, sep, path = spec.partition('=')
            if name in words or not re.fullmatch(r'[A-Z][A-Za-z0-9]*', name):
                p.error(f'bad or duplicate sequence name {name!r}')
            src = Path(path) if sep else a.walnut / 'Word Automata Library' / (name+'.txt')
            words[name] = Sequence.load(src)
        plan = Plan(read_command(a.command) if a.command else a.query)
        seconds = plan.run(a.walnut, words, keep=a.keep)
        proof = plan.lean(a.namespace, words)
        if a.standalone:
            theorem = 'query' if len(plan.root.machine.rows) == 1 else 'query_spec'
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
