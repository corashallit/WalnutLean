#!/usr/bin/env python3
"""Bundle a checked-in example with its local dependencies as one Lean file."""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
TARGETS = {
    'claim0': ('Examples.UseClaim0',),
    'prop6': ('Examples.Proposition6',),
    'successor': ('Examples.Successor',),
    'overlap': ('Examples.Overlap',),
    'recurrence': ('Examples.Recurrence',),
    'windows': ('Examples.Windows',),
    'both': ('Examples.Overlap', 'Examples.Recurrence'),
    'h8': ('Examples.Distribution',),
    'separation': ('Examples.Separation',),
    'paperfold': ('Examples.Paperfold',),
    'mixed': ('Examples.MixedWords',),
    'sums': ('Examples.Sumsets',),
}


def collect(roots):
    """Topological order for this project's plain, one-per-line imports."""
    seen = set()
    result = []

    def visit(mod):
        if mod in seen or mod in ('Std', 'Lean.Elab.Term'):
            return
        if not re.fullmatch(r'(WalnutLean|Examples)(?:\.[A-Za-z0-9_]+)*', mod):
            raise ValueError(f'unexpected import: {mod}')
        seen.add(mod)
        code = (ROOT / (mod.replace('.', '/')+'.lean')).read_text()
        for name in re.findall(r'^import (\S+)$', code, re.M):
            visit(name)
        result.append((mod, re.sub(r'^import .+\n', '', code, flags=re.M).strip()))

    for name in roots:
        visit(name)
    return result


def scoped(src):
    # Generated modules use two resource settings. Limit these to each theorem
    # in a combined file, so they never change the checking of later proofs.
    opts = list(dict.fromkeys(re.findall(
        r'^set_option (?:maxHeartbeats|maxRecDepth) [0-9]+$', src, re.M)))
    if not opts:
        return src
    for opt in opts:
        src = src.replace(opt+'\n', '')
    prefix = ''.join(opt+' in\n' for opt in opts)
    return re.sub(r'^theorem ', prefix + 'theorem ', src, flags=re.M)


def bundle(roots, header='import Std'):
    modules = [f'-- {name}\n{scoped(src)}' for name, src in collect(roots)]
    return '\n\n'.join(([header] if header else []) + modules) + '\n'


def report(theorem):
    return f'\n#check {theorem}\n#print axioms {theorem}\n'


def standalone(proof, theorem):
    """Include the checker with a freshly generated proof."""
    imports, code = proof.split('\n\n', 1)
    roots = tuple(s.removeprefix('import ') for s in imports.splitlines())
    return bundle(roots) + '\n' + scoped(code) + report(theorem)


def example(name, body=False):
    if name == 'sums' and not body:
        header = """import Std

-- Four sumset calculations of Bell, Lidbetter and Shallit, arXiv:1804.07996.
-- Read Examples.DigitSums for the definitions and Examples.Sumsets at the end
-- for the proofs that use the generated Walnut results.
-- https://github.com/corashallit/WalnutLean/blob/main/docs/Sums.md"""
        return bundle(TARGETS[name], header) + ''.join(
            report('Examples.Sumsets.'+t) for t in ('atLeastAsManyZeros', 'moreOnes',
                'oneDoesNotSuffice', 'missed', 'unbounded', 'totallyBalanced'))
    if name == 'mixed' and not body:
        return bundle(TARGETS[name]) + ''.join(
            report('Examples.MixedWords.'+t)
            for t in ('periodDoubling', 'balance', 'safe_rt2', 'safe_minrt2'))
    if name == 'paperfold' and not body:
        header = """import Std

-- The two P.txt conventions for the regular paperfolding word.
-- Old: https://cs.uwaterloo.ca/~shallit/Papers/P.txt
-- P:   Walnut at 88536d2, Word Automata Library/P.txt
-- Read the last namespace (Examples.Paperfold) for the application.
-- https://github.com/corashallit/WalnutLean/blob/main/docs/Indexing.md"""
        return bundle(TARGETS[name], header) + ''.join(
            report('Examples.Paperfold.'+t) for t in ('align', 'differs', 'transfer', 'signed'))
    if name == 'separation' and not body:
        header = """import Std

-- Two kinds of proof that a projection accepts every input.
-- Source relation: (y = 2^r or y = 2^(r+1)) and T[x] != T[x+y].
-- The prefix and suffix certificates use the same source and answer.
-- The main theorem is Examples.Separation.exact_sizes near the end.
-- https://github.com/corashallit/WalnutLean/blob/main/docs/Separation.md"""
        results = ('exact_sizes', 'exponential', 'at100', 'via_prefix', 'via_suffix')
        return bundle(TARGETS[name], header) + ''.join(
            report('Examples.Separation.'+t) for t in results)
    if body or name not in ('claim0', 'prop6'):
        return bundle(TARGETS[name], '' if body else 'import Std')
    tests = ['claim0'] if name == 'claim0' else ['claim0', 'claim1', 'claim2']
    commands = '\n'.join('-- ' + (ROOT/f'Examples/{c}.wal').read_text().strip() for c in tests)
    header = f"""import Std

-- From §3.5 of Cora and Jeffrey Shallit, https://arxiv.org/abs/2612.10148
{commands}
--
-- Run Lean on this file to check the proof and print its statement and axioms.
-- Generated with https://github.com/corashallit/WalnutLean"""
    theorem = 'Examples.Claim0.query' if name == 'claim0' else 'Examples.Proposition6.checked'
    return bundle(TARGETS[name], header) + report(theorem)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('example', choices=TARGETS)
    p.add_argument('-o', '--output', type=Path)
    p.add_argument('--body', action='store_true',
                   help='omit imports for inclusion after an existing import block')
    a = p.parse_args()
    text = example(a.example, a.body)
    if a.output:
        a.output.write_text(text)
    else:
        sys.stdout.write(text)


if __name__ == '__main__':
    main()
