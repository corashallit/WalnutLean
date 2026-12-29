#!/usr/bin/env python3
"""Count the reach of one-predicate input on a frozen set of published examples.

Inputs are data. Never run an attached script. Only the separate trial program
passes predicates accepted by Plan to a local build of Walnut.
"""

from __future__ import annotations

import argparse
import csv
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import re
import sys
import urllib.request

from bundle import ROOT
from walnutlean.formula import Parser
from walnutlean.generate import Plan

MANIFEST = ROOT/'benchmarks/papers.sha256'
BASE = 'https://cs.uwaterloo.ca/~shallit/'
HEAD = re.compile(r'(?im)^[ \t]*(def|eval|reg)\s+')
BODY = re.compile(r'(\w+)([^"“]*)["“]([^"”]*)["”]\s*[;:]+')
CALL = re.compile(r'\$(\w+)\s*\(([^()]*)\)')
REF = re.compile(r'\$(\w+)')


def sources(folder, fetch=False):
    for item in MANIFEST.read_text().splitlines():
        digest, path = item.split()
        # The first row documents the original index. It changes over time.
        if path == 'walnut-papers.html':
            continue
        if not re.fullmatch(r'(?:Papers/)?[A-Za-z0-9_.-]+\.txt', path):
            raise ValueError(path)
        local = folder/path
        if not local.exists() and fetch:
            with urllib.request.urlopen(BASE+path, timeout=30) as response:
                data = response.read(1_500_001)
            if sha256(data).hexdigest() != digest:
                raise ValueError(f'published file changed: {path}')
            local.parent.mkdir(exist_ok=True, parents=True)
            local.write_bytes(data)
        data = local.read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f'hash mismatch: {path}')
        yield path, data.decode('utf-16' if data[:2] in (b'\xff\xfe', b'\xfe\xff') else 'utf-8')


@dataclass(frozen=True)
class Entry:
    path: str
    line: int
    kind: str
    name: str
    extra: str
    body: str


def entries(path, text):
    heads = list(HEAD.finditer(text))
    for i, m in enumerate(heads):
        stop = heads[i+1].start() if i+1 < len(heads) else len(text)
        line = 1+text.count('\n', 0, m.start())
        match = BODY.match(text[m.end():stop].strip())
        if not match:
            raise ValueError(f'uncounted header {path}:{line}')
        name, extra, body = match.groups()
        yield Entry(path, line, m[1].lower(), name, extra.strip(), ' '.join(body.split()))


def isolated(entry):
    """The only gate used to select real trials."""
    if entry.kind in ('def', 'eval') and not entry.extra:
        try:
            return Plan(entry.body)
        except ValueError:
            pass
    return None


def distinct(corpus):
    jobs = {}
    for path, text in corpus.items():
        for e in entries(path, text):
            if isolated(e):
                jobs.setdefault(e.body, e)
    return list(jobs.values())


def shape(e, available):
    """Syntactic thought experiment only. No generated proof uses this text.

    Require affine arguments and a matching arity. Replace each call by
    a dummy atom with the same free variables to check the surrounding syntax.
    None for 'available' allows unresolved calls. No nested argument lists.
    """
    if e.extra:
        return None

    def replace(m):
        terms = m[2].split(',')
        if available is not None and available.get(m[1]) != len(terms):
            raise ValueError('unavailable definition')
        for term in terms:
            p = Parser(term)
            p.term()
            if p.peek() is not None:
                raise ValueError('unsupported argument')
        return '('+' & '.join(f'{t}=0' for t in terms)+')'

    try:
        return len(Plan(CALL.sub(replace, e.body)).root.order)
    except ValueError:
        return None


def probe(rows):
    # Track earlier def headers in the same file, including shadowing.
    defined, with_reg = {}, {}
    upstream = {}
    for e in rows:
        if e.kind == 'reg':
            tracks = e.extra.split()
            with_reg[e.name] = len(tracks) if tracks and set(tracks) == {'msd_2'} else None
            defined[e.name] = None
            upstream[e.name] = {e.line}
            continue
        plan = isolated(e)
        loose = shape(e, None)
        strict = shape(e, defined)
        plus = shape(e, with_reg)
        deps = set().union(*(upstream.get(k, set()) for k in REF.findall(e.body)))
        if e.kind == 'def':
            defined[e.name] = strict
            with_reg[e.name] = plus
            upstream[e.name] = deps | {e.line}
        yield e, dict(parsed=bool(plan), loose=loose is not None, chain=strict is not None,
                      with_reg=plus is not None), deps


def totals(rows):
    from collections import Counter
    clients = Counter(line for e, _, used in rows for line in used if line < e.line)
    results = {k: sum(f[k] for _, f, _ in rows)
               for k in ('parsed', 'loose', 'chain', 'with_reg')}
    return dict(headers=len(rows), evals=sum(e.kind == 'eval' for e, _, _ in rows),
                distinct=len({e.body for e, _, _ in rows}),
                named=sum('$' in e.body for e, _, _ in rows),
                system=sum('?' in e.body for e, _, _ in rows),
                minus=sum('-' in e.body for e, _, _ in rows),
                extra=sum(bool(e.extra) for e, _, _ in rows), **results,
                most_used=max(clients.values(), default=0) if len({e.path for e, _, _ in rows}) == 1 else '')


def collisions(corpus, walnut):
    """Compare tokens only, including the base, for same-name binary tables."""
    def normalized(text):
        return ' '.join(line.split('#')[0] for line in text.splitlines()).split()

    for path, text in corpus.items():
        stock = walnut/'Word Automata Library'/Path(path).name
        if not stock.is_file():
            continue
        a, b = normalized(text), normalized(stock.read_text())
        if a[:2] == b[:2] == ['msd_2', '0']:
            yield dict(file=path, comparison='same' if a == b else 'different',
                       stock_sha256=sha256(stock.read_bytes()).hexdigest())


def survey(corpus):
    all_rows = []
    for path, text in corpus.items():
        rows = list(probe(entries(path, text)))
        if rows:
            yield dict(file=path, **totals(rows))
            all_rows.extend(rows)
    yield dict(file='ALL', **totals(all_rows))
    yield dict(file='EVAL', **totals([r for r in all_rows if r[0].kind == 'eval']))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder', type=Path)
    p.add_argument('--fetch', action='store_true', help='download missing pinned inputs')
    p.add_argument('--words', type=Path, metavar='WALNUT',
                   help='instead, compare common one-track msd_2 filenames with Walnut')
    args = p.parse_args()
    corpus = dict(sources(args.folder, args.fetch))
    rows = list(collisions(corpus, args.words) if args.words else survey(corpus))
    if not rows:
        p.error('no matching data')
    writer = csv.DictWriter(sys.stdout, rows[0].keys(), lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)


if __name__ == '__main__':
    main()
