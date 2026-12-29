#!/usr/bin/env python3
"""Read the two comparison examples with each choice of final word."""

import argparse
import json
from pathlib import Path
import re
import tempfile

from papers import entries, probe, sources
from walnutlean.walnut import run


def compare(corpus, home, path, key, i, last, folder):
    data = list(probe(entries(path, corpus[path])))
    targets = {'subs': 'ijmn', 'factoreq': 'ijn', 'pal': 'in', 'unbal2': 'in'}
    if key == 'PD':
        targets.update(rt2='jnp', minrt2='jnp')
    req, uses = {}, {}
    for e, _, _ in data:
        if e.name in targets:
            formula = e.body.replace('T[', last+'[')
            req[e.name] = (formula, tuple(targets[e.name]))
            if 'T[' in e.body:
                uses[e.name] = [z.name for z, _, deps in data if e.line in deps]
    tests = dict(balance=f'$unbal2({i},3)')
    if key == 'PD':
        tests.update(branch=f'$rt2({i},3,1)', zero=f'$minrt2({i},3,0)',
                     two=f'$minrt2({i},3,2)')
    req.update({name: (text, ()) for name, text in tests.items()})
    # Only pass definitions from the two hash-pinned files and literal calls.
    table = folder/(key+'.txt')
    table.write_text(corpus['Papers/'+key+'.txt'])
    machines, _ = run(home, req, {key: table, 'T': home/'Word Automata Library/T.txt'})
    answers = {text: machines[name].final[0] for name, text in tests.items()}
    return dict(file=path, last=last, uses=uses, answers=answers)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder', type=Path)
    p.add_argument('--walnut', type=Path, required=True)
    args = p.parse_args()
    corpus = dict(sources(args.folder))
    group = ('tm', 'rs', 'rs2', 'periodd', 'paperf', 'paperf2', 'fib')
    for file in group:
        path = f'Papers/{file}.txt'
        rows = list(probe(entries(path, corpus[path])))
        words = sorted({key for e, _, _ in rows for key in re.findall(r'\b([A-Z]\w*)\[', e.body)})
        print(json.dumps(dict(file=path, commands=len(rows), words=words)), flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        for path, key, i in [('Papers/periodd.txt', 'PD', 2), ('Papers/paperf.txt', 'P', 0)]:
            for last in ('T', key):
                print(json.dumps(compare(corpus, args.walnut, path, key, i, last, Path(tmp))),
                      flush=True)


if __name__ == '__main__':
    main()
