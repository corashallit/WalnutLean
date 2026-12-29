#!/usr/bin/env python3
"""Export uniform kernel checks for all completed union searches.

Run --generate once, then --check on the generated files. No call to
Walnut or downloads. The untrusted generator uses NumPy. The standalone
files require only the Lean distribution.
"""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import time

import numpy as np

from basis_study import cases, product, table_hash
from bulk import standalone
from bundle import ROOT
from intermediates import PIN
from walnutlean.columns import literal, packed

BYTES = 'little'


def transpose(masks, width):
    result = [bytearray((len(masks)+7)//8) for _ in range(width)]
    for i, mask in enumerate(masks):
        while mask:
            low = mask & -mask
            result[low.bit_length()-1][i//8] |= 1 << (i % 8)
            mask ^= low
    return [int.from_bytes(row, BYTES) for row in result]


def bank(values):
    if len(values) == 1:
        return '(.leaf ('+literal(values[0])+'))'
    return '(.split '+bank(values[::2])+'\n  '+bank(values[1::2])+')'


def source_rows(n, cols):
    # Record every edge, including repeated transitions. Use a single
    # packed integer per state. Low slots are earlier edges.
    w = ((n*len(cols)-1).bit_length()+7)//8
    dtype = np.dtype('<u4' if w <= 4 else '<u8')
    w = dtype.itemsize
    src = np.concatenate([x for x, _ in cols])
    dest = np.concatenate([y.astype(dtype)+n*a for a, (_, y) in enumerate(cols)])
    count = np.bincount(src, minlength=n)
    data = dest[np.argsort(src, kind='stable')].astype(dtype).tobytes()
    offsets = np.cumsum(np.r_[0, count])*w
    rows = [int.from_bytes(data[l:r], BYTES) for l, r in zip(offsets, offsets[1:])]
    return list(map(int, count)), w*8, rows


def answer_rows(states, edges):
    w = max(1, ((len(states)-1).bit_length()+7)//8)
    return w*8, [int.from_bytes(b''.join(int(t).to_bytes(w, BYTES) for t in row), BYTES)
                 for row in edges]


def parts(cost):
    depth = ((cost-1)//3200).bit_length()
    if depth == 0:
        return 'by decide +kernel'
    return ('by\n  apply pieces\n'+'  all_goals apply Piece.halve\n'*depth
            +'  all_goals decide +kernel')


def proof(ns, source, cert, answer):
    start, final, cols = source
    basis, _, terms = cert
    states, edges = answer
    n, k, m, r = len(final), len(cols), len(states), len(basis)
    count, stride, data = source_rows(n, cols)
    width, rows = answer_rows(states, edges)
    labels = transpose(basis, n)
    rules = transpose([x for col in terms for x in col], r)
    rule_data = ',\n  '.join(map(literal, rules))
    end = sum((x & 1) << i for i, x in enumerate(states))
    return f"""namespace {ns}
open WalnutLean WalnutLean.UnionBasis

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def sourceRows : Bank := {bank(data)}
def counts : Bank := {bank(count)}

def input : Rows where
  size := {n}
  start := ⟨{start}, by decide⟩
  final := {literal(packed(final))}
  count := counts.get
  letter q j := Packed.get ⟨{stride}, sourceRows.get q⟩ j / {n}
  dest q j := Packed.get ⟨{stride}, sourceRows.get q⟩ j

def targetRows : Bank := {bank(rows)}

def answer : Target where
  size := {m}
  pos := by decide
  final := {literal(end)}
  dest q a := Packed.get ⟨{width}, targetRows.get q⟩ a

def rules : Rule where
  size := {r}
  rows := [
  {rule_data}]

def sourceBits : Bank := {bank(labels)}
def targetBits : Bank := {bank(states)}

theorem source_ok : every input.size (input.test rules sourceBits.get) = true :=
  {parts(max(n*r, sum(count)))}

theorem answer_ok : every answer.size ((answer.graph {k}).test rules targetBits.get) = true :=
  {parts(max(m*r, k*m))}

theorem language (w : List (Fin {k})) : (input.input {k}).accepts w ↔ answer.accepts w :=
  equivalent (by decide +kernel) (by decide +kernel) (by decide +kernel) source_ok answer_ok w

#print axioms language
end {ns}
"""


def export(info, raw, repo):
    source, cert, answer = product(info, raw)
    digest = table_hash(*answer)
    name = info['name']
    expected = {r['name']: r for r in map(json.loads, (ROOT/'benchmarks/bases.jsonl')
                                        .read_text().splitlines())}[name]
    if expected['sha256'] != digest:
        raise ValueError('reconstructed a different answer for '+name)
    body = proof('UnionStudy.'+name, source, cert, answer)
    path = 'systems/walnut/'+name+'.ba'
    ref = f'https://github.com/jn1z/OTF_benchmarks/blob/{PIN}/{path}'
    notice = (repo/'LICENSE.txt').read_text().strip()
    src = 'import WalnutLean.MaskLiteral\nimport WalnutLean.UnionCheck\n\n'
    src += f'-- Input data from {ref}\n-- SHA-256 {info["sha256"]}\n'
    src += '-- Input letters numbered from 0 in increasing order of the BA labels.\n'
    src += '\n'.join('-- '+line if line else '--' for line in notice.splitlines()) + '\n\n'
    return standalone(src+body)


def unique(repo):
    seen = set()
    for info, _, raw in cases(repo):
        digest = info['sha256']
        if digest not in seen:
            seen.add(digest)
            yield info, raw


def check(path, timeout, memory):
    log = path.with_suffix('.log')
    cmd = ['lean', '-j1', f'-M{memory}', '-DautoImplicit=false', '-DwarningAsError=true',
           str(path)]
    start = time.perf_counter()
    with log.open('wb') as output:
        try:
            p = subprocess.run(cmd, cwd=ROOT, stdout=output, stderr=subprocess.STDOUT,
                               timeout=timeout)
        except subprocess.TimeoutExpired:
            return dict(status='timeout', seconds=round(time.perf_counter()-start, 3))
    seconds = round(time.perf_counter()-start, 3)
    text = log.read_text(errors='replace')
    names = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', text)
    axioms = sorted({x.strip() for m in names for x in m.split(',')})
    if p.returncode or not names or set(axioms) - {'propext', 'Classical.choice', 'Quot.sound'}:
        reason = 'error'
        if 'memory' in text.lower():
            reason = 'memory'
        elif 'heartbeat' in text.lower():
            reason = 'heartbeats'
        return dict(status=reason, code=p.returncode, seconds=seconds)
    return dict(status='pass', seconds=seconds, axioms=axioms)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('repo', type=Path)
    p.add_argument('-o', '--dir', type=Path, default=ROOT/'build/union')
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument('--generate', action='store_true')
    mode.add_argument('--check', action='store_true')
    p.add_argument('--timeout', type=int, default=900)
    p.add_argument('--memory', type=int, default=5000)
    args = p.parse_args()
    args.dir.mkdir(exist_ok=True, parents=True)
    for info, raw in unique(args.repo):
        path = (args.dir/(info['name']+'.lean')).resolve()
        if args.generate:
            path.write_text(export(info, raw, args.repo))
        details = dict(name=info['name'], bytes=path.stat().st_size,
                       sha256=sha256(path.read_bytes()).hexdigest())
        if args.check:
            details.update(timeout=args.timeout, memory=args.memory,
                           **check(path, args.timeout, args.memory))
        print(json.dumps(details), flush=True)


if __name__ == '__main__':
    main()
