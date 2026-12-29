#!/usr/bin/env python3
"""Recheck the theorem against the authors' Auto8 and Construction modules."""

from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
FILES = {
    'Construction': 'c1f08c837577bda74511b84dfa7f40a0d9962c780b6b053b765c18e9dccef481',
    'Auto8': '08f06ed6166162aea0cbfc277759c03c811d3ebdb972d0c46816ed8db477ef1e',
}
LOCAL = ['WalnutLean/' + x for x in
         ('Digits', 'Machine', 'Projection', 'Tables', 'Linear', 'Numeral', 'Suffix',
          'Sequence', 'Pair', 'Replay')]
LOCAL += ['WalnutLean']
EXAMPLES = {
    'Claim0': ['Examples/Claim0'],
    'Proposition6': ['Examples/Claim0', 'Examples/Claim1', 'Examples/Claim2',
                     'Examples/Proposition6'],
    'HankelEight': ['Examples/Locations', 'Examples/HankelData', 'Examples/Hankel',
                    'Examples/Distribution'],
}


def sources(archive, directory, port):
    """Extract just two known .lean files. Ignore the rest of the zip."""
    (directory / 'HankelEight').mkdir()
    with zipfile.ZipFile(archive) as z:
        for name, digest in FILES.items():
            src = z.read(f'HankelEight/HankelEight/{name}.lean')
            if hashlib.sha256(src).hexdigest() != digest:
                raise ValueError(f'{name}.lean differs from the checked release')
            if port and name == 'Auto8':
                # Lean 4.33.1 no longer applies the reverse simp rule here.
                # Restrict the forward rule to the current n, then close by rfl.
                assert src.count('← sign_eq'.encode()) == src.count(b'sign_succ, b]') == 2
                src = src.replace('← sign_eq'.encode(), b'sign_eq n')
                src = src.replace(b'sign_succ, b]', b'sign_succ, b]\n  rfl')
            (directory / f'HankelEight/{name}.lean').write_bytes(src)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('archive', type=Path, help='HankelEight.zip from the paper web page')
    p.add_argument('--lean', metavar='BIN', default='lean',
                   help='path to Lean 4.19.0 (original) or 4.33.1 (package default)')
    group = p.add_mutually_exclusive_group()
    group.add_argument('--claim0', dest='goal', action='store_const', const='Claim0',
                       help='check just the original square test')
    group.add_argument('--prop6', dest='goal', action='store_const', const='Proposition6',
                       help='check all three original commands together')
    p.set_defaults(goal='HankelEight')
    args = p.parse_args()
    goal = args.goal
    examples = EXAMPLES[goal]
    lean = shutil.which(args.lean)
    if not lean:
        p.error(f'no such Lean executable: {args.lean}')
    lean = str(Path(lean).absolute())
    version = subprocess.check_output([lean, '--version'], cwd=ROOT, text=True)
    port = 'version 4.33.1,' in version
    if not port and 'version 4.19.0,' not in version:
        p.error('expected Lean 4.19.0 or 4.33.1')
    print(version.strip(), flush=True)
    # Resolve the elan shim while still in the project containing lean-toolchain.
    prefix = subprocess.check_output([lean, "--print-prefix"], cwd=ROOT, text=True).strip()
    lean = str(Path(prefix) / "bin" / "lean")
    with tempfile.TemporaryDirectory(prefix='check-hankel-') as tmp:
        base = Path(tmp)
        print('Porting two Auto8 simp proofs in a temporary directory.' if port
              else 'Using both supplement modules byte for byte.', flush=True)
        sources(args.archive, base, port)
        search = [str(base)]
        modules = ['HankelEight/' + x for x in FILES]
        if port:
            search.append(str(ROOT / '.lake/build/lib/lean'))
            if not (Path(search[-1]) / (examples[-1]+'.olean')).is_file():
                p.error('first run lake build ' + examples[-1].replace('/', '.'))
        else:
            # This version cannot reuse .oleans built by the newer compiler.
            for name in LOCAL + examples:
                dest = base / (name+'.lean')
                dest.parent.mkdir(exist_ok=True)
                shutil.copyfile(ROOT / (name+'.lean'), dest)
            modules.extend(LOCAL + examples)
        (base / 'Integration').mkdir()
        for name in ('Word', goal):
            path = f'Integration/{name}.lean'
            shutil.copyfile(ROOT / path, base / path)
            modules.append(f'Integration/{name}')
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(search))
        for name in modules:
            print(f'Checking {name}', flush=True)
            subprocess.run([lean, '-j1', '-o', name+'.olean', name+'.lean'],
                           cwd=base, env=env, check=True)


if __name__ == '__main__':
    main()
