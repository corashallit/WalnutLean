#!/usr/bin/env python3
"""Compare all six archived sumset answers with stock Walnut's results.

Use the original fixed-budget survey to decide which four proof exports to
include. The only changes to those exports are imports, comments and namespaces.
"""

from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import re
import tempfile

from bundle import ROOT
from papers import distinct, sources
from walnutlean.generate import Plan, Sequence
from walnutlean.machines import DFA


def table(text):
    """One binary track, with missing transitions interpreted as rejection."""
    base, *lines = [s.split() for s in text.splitlines() if s.strip()]
    if base != ['msd_2']:
        raise ValueError('expected one msd_2 column')
    rows, final = [], []
    for line in lines:
        if len(line) == 2:
            state, bit = map(int, line)
            if state != len(rows) or bit not in (0, 1):
                raise ValueError(line)
            rows.append([None, None])
            final.append(bool(bit))
        else:
            a, sep, q = line
            if sep != '->' or a not in ('0', '1') or rows[-1][int(a)] is not None:
                raise ValueError(line)
            rows[-1][int(a)] = int(q)
    n = len(rows)
    if any(t is not None and not 0 <= t < n for row in rows for t in row):
        raise ValueError('invalid target state')
    if any(None in row for row in rows):
        rows.append([n, n])
        final.append(False)
    return DFA(1, tuple(tuple(n if t is None else t for t in row) for row in rows),
               tuple(final)), n


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('folder', type=Path, help='the checked files downloaded by papers.py')
    p.add_argument('-o', '--output', type=Path, required=True)
    source = p.add_mutually_exclusive_group(required=True)
    source.add_argument('--walnut', type=Path)
    source.add_argument('--saved', type=Path, help='retain the exact survey results')
    args = p.parse_args()
    corpus = dict(sources(args.folder))
    results = {r['number']: r for r in map(json.loads, (ROOT/'benchmarks/papers.jsonl')
                                          .read_text().splitlines()) if r['variant'] == 'both'}
    parts = ['import WalnutLean\nimport WalnutLean.Letter',
             '-- Bell, Lidbetter and Shallit, arXiv:1804.07996. See scripts/sumsets.py.']
    names = []
    for i, e in enumerate(distinct(corpus), 1):
        if not re.fullmatch(r'Papers/thm[0-9]+\.txt', e.path):
            continue
        row = results[i]
        key, = row['words']
        names.append(key)
        _, src, out = corpus[e.path].split('msd_2')
        src = 'msd_2'+src.split('The Walnut command is')[0].rstrip()+'\n'
        answer, n = table('msd_2'+out)
        digest = sha256(repr(answer).encode()).hexdigest()
        if digest != row['root_sha256'] or e.name != row['name']:
            raise ValueError('archived and measured answers differ for '+e.path)
        print(json.dumps(dict(file=e.path, word=key, archived=n, completed=len(answer.rows),
                              table_sha256=digest, short_budget=row['status'])))
        if row['status'] != 'pass':
            continue
        plan = Plan(e.body)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/(key+'.txt')
            path.write_text(src)
            seqs = {key: Sequence.load(path)}
            if args.saved:
                directory = args.saved/str(i)/'both'
                for node in plan.nodes.values():
                    node.machine = DFA.load(directory/'Result', node.name, node.order)
            else:
                plan.run(args.walnut, seqs)
            if plan.root.machine != answer:
                raise ValueError('unexpected answer for '+key)
            code = plan.lean('Study.Q'+str(i), seqs, strategy='auto')
            if args.saved and not (directory/'Trial.lean').read_text().startswith(code):
                raise ValueError('proof changed for '+key)
        code = code.split('\n\n', 1)[1].replace('Study.Q'+str(i), 'Examples.SumData.'+key)
        parts.append('-- https://cs.uwaterloo.ca/~shallit/'+e.path+'\n'+code.strip())
    if names != ['GE', 'QQ', 'OV', 'LT', 'GT', 'TB']:
        raise ValueError('unexpected worksheets')
    args.output.write_text('\n\n'.join(parts)+'\n')


if __name__ == '__main__':
    main()
