#!/usr/bin/env python3
"""Reprove the same H8 statement with the authors' Reps8 and with WalnutLean.

Run with Lean 4.19.0 to use the original supplement unchanged. Each timed
proof starts in a fresh Lean process. Only hash-checked files are read from
the archive. None of the machine proofs can import the repetition proof.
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
import tempfile
import zipfile

from benchmark import CASES, H8_HASH
from bridge import LOCAL, sources
from bundle import ROOT, scoped
from measure import measured
from walnutlean.generate import Plan, Sequence

REPS = '1e588fb7a2bf12b20b28c70f6db0f0c82e372d02d9e10ff0e90e9974942a80a4'
GOAL = 'Integration.proposition6 : Examples.Proposition6.Statement Hankel.a'

# The original upper bound starts at 7. At 6 the original even_run applies.
# The explicit starts for powers of two imply unboundedness.
DIRECT = """
namespace Hankel.Repetitions

theorem upper6 (i n : Nat) (hn : 6 ≤ n) : ¬ Period i (2*n-3) n := by
  by_cases h : 7 ≤ n
  · exact upper i n h
  have e : n = 6 := by omega
  subst n
  intro t
  exact even_run i 3 (by decide) (cut (matching i _ 6 3 (by decide) (by decide) t) 2 (by decide))

end Hankel.Repetitions

open Hankel.Repetitions

theorem """ + GOAL + """ := by
  refine ⟨squarefree, upper6, ?_⟩
  intro n
  have h : n+8 < 2^(n+8) := Nat.lt_two_pow_self
  exact ⟨_, 2^(n+8), by omega, sharp _ (by omega)⟩
"""

CLASSIFY = """
open Examples.Hankel Examples.HankelData

theorem """ + GOAL + """ := by
  have h := Integration.word_eq (M := wordH8) (by decide +kernel) wordH8_padded
  unfold Examples.Proposition6.Statement Examples.Proposition6.Period
  simp only [← h, Int.ofNat_inj]
  exact ⟨squarefree, upper, unbounded⟩
"""

def body(name):
    text = (ROOT/(name+'.lean')).read_text()
    return re.sub(r'^import .+\n', '', text, flags=re.M).strip()


def generate(args, name, word):
    plan = Plan(CASES[name][0], carry=args.carry)
    plan.run(args.walnut, word)
    module = 'HankelData' if name == 'Hankel' else name
    code = plan.lean('Examples.'+module, word, strategy='auto')
    return scoped(code.split('\n\n', 1)[1]), plan.root.name


def variants(args):
    with zipfile.ZipFile(args.archive) as z:
        original = z.read('HankelEight/HankelEight/Reps8.lean')
    if hashlib.sha256(original).hexdigest() != REPS:
        raise ValueError('Reps8.lean differs from the release')
    if hashlib.sha256(args.h8.read_bytes()).hexdigest() != H8_HASH:
        raise ValueError('expected the original H8.txt')
    seq = {'H8': Sequence.load(args.h8)}
    prop = body('Examples/Proposition6')
    statement = prop.split('theorem checked')[0]+'end Examples.Proposition6\n'
    yield 'direct', original.decode()+'\n'+statement+DIRECT
    extra = 'import WalnutLean.Carry\n' if args.carry else ''
    start = 'import HankelEight.Auto8\nimport WalnutLean\n'+extra+'\n'+body('Integration/Word')+'\n\n'
    proof = body('Integration/Proposition6').replace('#print axioms proposition6', '')
    if 'three' in args.variant:
        three = '\n\n'.join(generate(args, f'Claim{i}', seq)[0] for i in range(3))
        yield 'three', start+three+'\n\n'+prop+'\n\n'+proof+'\n'
    if 'classify' in args.variant:
        proof, root = generate(args, 'Hankel', seq)
        # The projection count affects the name of the final table only.
        use = body('Examples/Hankel').replace('m18.step', root+'.step')
        code = '\n\n'.join([proof, body('Examples/Locations'), use, statement])
        yield 'classify', start+code+CLASSIFY


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--lean', default='lean', help='path to Lean 4.19.0')
    parser.add_argument('--walnut', type=Path, required=True)
    parser.add_argument('--h8', type=Path, required=True)
    parser.add_argument('--runs', type=int, default=1)
    parser.add_argument('--carry', action='store_true')
    parser.add_argument('--variant', choices=['direct', 'three', 'classify'], action='append')
    args = parser.parse_args()
    if args.runs < 1:
        parser.error('expected positive --runs')
    args.variant = args.variant or ['direct', 'three', 'classify']
    prefix = subprocess.check_output([args.lean, '--print-prefix'], cwd=ROOT, text=True).strip()
    lean = str(Path(prefix)/'bin/lean')
    if 'version 4.19.0,' not in subprocess.check_output([lean, '--version'], text=True):
        parser.error('expected the paper toolchain, Lean 4.19.0')
    with tempfile.TemporaryDirectory(prefix='h8-compare-') as tmp:
        base = Path(tmp)
        sources(args.archive, base, False)
        env = dict(os.environ, LEAN_PATH=str(base))
        modules = LOCAL + (['WalnutLean/Carry'] if args.carry else [])
        for mod in ['HankelEight/Construction', 'HankelEight/Auto8', *modules]:
            if mod in modules:
                dest = base/(mod+'.lean')
                dest.parent.mkdir(exist_ok=True)
                dest.write_bytes((ROOT/(mod+'.lean')).read_bytes())
            proc = subprocess.run([lean, '-j1', '-o', mod+'.olean', mod+'.lean'],
                                  cwd=base, env=env, stdout=subprocess.PIPE, text=True)
            if proc.returncode:
                raise RuntimeError(f'could not build {mod}: {proc.stdout[-2000:]}')
        files = []
        for variant, text in variants(args):
            if variant not in args.variant:
                continue
            # Instantiate the exact same type and audit its axioms each time.
            src = base/(variant+'.lean')
            src.write_text(text+'\nexample : '+GOAL.split(' : ')[1]+' := Integration.proposition6\n'
                           '#print axioms Integration.proposition6\n')
            files.append((variant, src.name))
            print(json.dumps(dict(phase='source', variant=variant, bytes=len(text.encode()),
                                  nonblank_lines=sum(bool(x.strip()) for x in text.splitlines()))),
                  flush=True)
        for i in range(args.runs):
            k = i % len(files)
            for variant, src in files[k:]+files[:k]:
                log = base/'out'
                with log.open('w') as out:
                    try:
                        timing = measured([lean, '-j1', src], cwd=base, env=env, stdout=out)
                    except RuntimeError:
                        print('\n'.join(line[:180] for line in log.read_text().splitlines()[:20]),
                              file=sys.stderr)
                        raise
                results = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log.read_text())
                axioms = {x.strip() for result in results for x in result.split(',')}
                if not results or axioms - {'propext', 'Quot.sound', 'Classical.choice'}:
                    raise RuntimeError(log.read_text()[-1000:])
                print(json.dumps(dict(phase='lean', variant=variant, run=i+1,
                                      axioms=sorted(axioms), **timing)), flush=True)


if __name__ == '__main__':
    main()
