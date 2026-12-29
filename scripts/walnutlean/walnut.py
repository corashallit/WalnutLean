"""Run Walnut on a fresh directory and import the resulting msd_2 machines."""

from __future__ import annotations

from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

from .machines import DFA

STRATEGIES = ('SC', 'Brz', 'CCL', 'CCLS', 'BRZCCL', 'BRZCCLS')


def run(home: Path, requests: dict[str, tuple[str, tuple[str, ...]]],
        words: dict[str, Path] | None = None, *, jar: Path | None = None,
        keep: Path | None = None, timeout: int = 180, strategy: str | None = None,
        apply_to: set[str] | None = None):
    """Run a batch of trusted local queries. Never reuse stale results."""
    home = home.resolve()
    jar = jar.resolve() if jar else home / 'target' / 'Walnut-all.jar'
    if not jar.is_file():
        raise FileNotFoundError(f'Build Walnut first, missing {jar}')
    if strategy is not None and strategy not in STRATEGIES:
        raise ValueError('unknown Walnut determinization strategy')
    # Walnut consults its strategy map only while logging a command. With
    # the silent ';' terminator it can silently fall back to SC.
    end = '::' if strategy else ';'
    program = []
    for name, (formula, _) in requests.items():
        if not re.fullmatch(r'[a-zA-Z][a-zA-Z0-9]*', name):
            raise ValueError(f'bad machine name {name!r}')
        if any(c in formula for c in '";:\n\r'):
            raise ValueError('expected a single Walnut predicate')
        use = strategy and (apply_to is None or name in apply_to)
        prefix = f'[strategy * {strategy}]' if use else ''
        program.append(f'{prefix}def {name} "{formula}"{end}')
    script = '\n'.join(program + ['exit;', ''])
    with tempfile.TemporaryDirectory(prefix='walnutlean-') as tmp:
        session = Path(tmp)
        library = session / 'Word Automata Library'
        library.mkdir()
        for name, path in (words or {}).items():
            if not re.fullmatch(r'[A-Z][A-Za-z0-9]*', name):
                raise ValueError(f'bad sequence name {name!r}')
            shutil.copyfile(path, library / (name + '.txt'))
        before = time.perf_counter()
        try:
            proc = subprocess.run(
                ['java', '-Xmx2g', '-jar', str(jar), f'--session-dir={session}',
                 f'--home-dir={home}'], input=script, cwd=tmp, text=True,
                errors='replace', stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                timeout=timeout, check=False)
        except subprocess.TimeoutExpired as exc:
            raise RuntimeError(f'Walnut exceeded {timeout}s. Try --walnut-strategy Brz '
                               'or increase --timeout.') from exc
        elapsed = time.perf_counter() - before
        if keep is not None:
            keep.mkdir(parents=True, exist_ok=True)
            (keep / 'commands.txt').write_text(script)
            (keep / 'output.log').write_text(proc.stdout)
            if (session / 'Result').is_dir():
                shutil.copytree(session / 'Result', keep / 'Result', dirs_exist_ok=True)
        missing = [k for k in requests if not (session / 'Result' / (k+'.txt')).is_file()]
        if proc.returncode or missing or re.search(r'Exception|\bERROR\b', proc.stdout):
            raise RuntimeError(f'Walnut failed ({proc.returncode}), missing {missing}\n'
                               + proc.stdout[-2000:])
        machines = {k: DFA.load(session / 'Result', k, order)
                    for k, (_, order) in requests.items()}
        return machines, elapsed

