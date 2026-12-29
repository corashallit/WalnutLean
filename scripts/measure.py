#!/usr/bin/env python3
"""Measure one command per process, printing child resource use on stderr."""

import json
from pathlib import Path
import resource
import subprocess
import sys
import time


def stats(usage, before=None):
    unit = 1024**2 if sys.platform == 'darwin' else 1024
    elapsed = usage.ru_utime + usage.ru_stime
    if before is not None:
        elapsed -= before.ru_utime + before.ru_stime
    return {'cpu_s': round(elapsed, 3),
            'peak_mib': round(usage.ru_maxrss/unit, 1)}


def measured(command, **options):
    """Fresh parent per invocation so max RSS does not carry across trials."""
    proc = subprocess.run([sys.executable, str(Path(__file__).resolve()), *command],
                          text=True, stderr=subprocess.PIPE, **options)
    if proc.returncode:
        if proc.stdout:
            print(proc.stdout, file=sys.stderr)
        raise RuntimeError(proc.stderr)
    err, _, data = proc.stderr.rstrip().rpartition('\n')
    if err:
        print(err, file=sys.stderr)
    result = json.loads(data)
    return {k: result[k] for k in ('wall_s', 'cpu_s', 'peak_mib')}


if __name__ == '__main__':
    if len(sys.argv) < 2:
        raise SystemExit('usage: python3 scripts/measure.py COMMAND [ARGS...]')
    start = time.perf_counter()
    result = subprocess.run(sys.argv[1:])
    report = {'name': Path(sys.argv[-1]).name, 'exit': result.returncode,
              'wall_s': round(time.perf_counter()-start, 3),
              **stats(resource.getrusage(resource.RUSAGE_CHILDREN))}
    print(json.dumps(report), file=sys.stderr)
    sys.exit(result.returncode)
