#!/usr/bin/env python3
"""Run Walnut and emit a Lean proof. No Lean installation is needed to generate."""

import argparse
from pathlib import Path
import re
import sys

from walnutlean.generate import Plan, Sequence


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('query', help='predicate over natural numbers in the supported fragment')
    p.add_argument('--walnut', type=Path, required=True, help='built Walnut checkout')
    p.add_argument('--word', action='append', default=[], metavar='NAME[=PATH]',
                   help='use an msd_2 sequence from Walnut or a local text file')
    p.add_argument('--namespace', default='Demo')
    p.add_argument('--output', '-o', type=Path, help='write Lean here instead of stdout')
    p.add_argument('--keep', type=Path, help='save Walnut commands, log and result files')
    a = p.parse_args()
    try:
        words = {}
        for spec in a.word:
            name, sep, path = spec.partition('=')
            if name in words or not re.fullmatch(r'[A-Z][A-Za-z0-9]*', name):
                p.error(f'bad or duplicate sequence name {name!r}')
            src = Path(path) if sep else a.walnut / 'Word Automata Library' / (name+'.txt')
            words[name] = Sequence.load(src)
        plan = Plan(a.query)
        seconds = plan.run(a.walnut, words, keep=a.keep)
        proof = plan.lean(a.namespace, words)
        print(f'Walnut took {seconds:.2f}s for {len(plan.nodes)} predicates.', file=sys.stderr)
        if a.output:
            a.output.write_text(proof, encoding='utf-8')
        else:
            sys.stdout.write(proof)
    except (OSError, ValueError, RuntimeError) as e:
        p.error(str(e))


if __name__ == '__main__':
    main()
