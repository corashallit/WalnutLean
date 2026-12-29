#!/usr/bin/env python3
"""Summarize recorded trials without Lean, Walnut or network access."""

from collections import Counter, defaultdict
import csv
import gzip
from hashlib import sha256
from pathlib import Path
import json
from statistics import median

BASE = Path(__file__).resolve().parents[1]/'benchmarks'
CATEGORIES = {
    'individual indices': (157, 159, 163),
    'repeated or complementary blocks': (169, 170, 171, 172, 210, 212, 228),
    'eventual periodicity': (214, 394),
    'return times': (218, 219, 220, 221, 222, 223, 224),
    'block equality': (259, 293, 320),
    'no new proof': (160, 164, 165, 497, 673, 674),
}


def read(file):
    return [json.loads(s) for s in (BASE/(file+'.jsonl')).read_text().splitlines()]


def controls():
    groups = defaultdict(list)
    for item in read('controls/shifts')+read('controls/h8'):
        if item['phase'] == 'lean':
            groups[item.get('case', 'H8'), item['variant']].append(item['wall_s'])
    for item in read('controls/mo')[1:]:
        groups['MO', item['name'][5:-5]].append(item['wall_s'])
    for item in read('controls/replay'):
        if item['phase'] == 'replay':
            groups['replay', item['source']].append(item['wall_s'])
    for (case, variant), values in groups.items():
        if len(values) != 3:
            raise ValueError('expected three observations')
        print(f'{case:13} {variant:24} {median(values):7.3f}')


def suite(kind):
    before, after = ('prefix', 'auto') if kind == 'direction' else ('auto', 'carry')
    log = read('operations/suite-'+kind)
    results, timing = {}, defaultdict(list)
    for row in log[1:]:
        if row['phase'] == 'render':
            results[row['case'], row['variant']] = row
        if row['phase'] == 'lean':
            timing[row['case'], row['variant']].append(row['wall_s'])
        if row['phase'] == 'failure':
            raise ValueError(row)
    names = {r['case'] for r in log if r['phase'] == 'trace'}
    if len(names) != log[0]['selected']:
        raise ValueError('unexpected case count')
    pairs = {name for name in names if (name, before) in results and (name, after) in results}
    if {f'test{i}' for ids in CATEGORIES.values() for i in ids} != names:
        raise ValueError('update categories for this version of the suite')
    print(f'\n{before} vs {after} on {len(names)} cases. {len(names-pairs)} identical exports.')
    print('group                                  changed   edges A/B       bytes A/B       sum medians A/B   faster')

    def report(group, cases):
        if not cases:
            return
        def total(field, method):
            return sum(results[x, method][field] for x in cases)

        def secs(x, method):
            return median(timing[x, method])
        a, b = before, after
        print(f'{group:38} {len(cases):3d}   '
              f'{total("edges", a):6}/{total("edges", b):<6}    '
              f'{total("bytes", a):6}/{total("bytes", b):<6}       '
              f'{sum(secs(x, a) for x in cases):7.3f}/{sum(secs(x, b) for x in cases):7.3f} '
              f'{sum(secs(x, a)>secs(x, b) for x in cases):4d}')
    for group, ids in CATEGORIES.items():
        report(group, pairs & {f'test{i}' for i in ids})
    report('all changed', pairs)
    for field in ('edges', 'bytes'):
        print(f'Fewer {field}:',
              sum(results[x, before][field] > results[x, after][field] for x in pairs))


def bulk():
    groups = defaultdict(list)
    for row in read('bulk/pairs'):
        if row['phase'] == 'lean':
            groups[row['offset'], row['variant']].append(row['wall_s'])
    for (k, v), values in groups.items():
        print('bulk', k, v, median(values))
    for path in ('operations/direction', 'operations/queries'):
        groups.clear()
        for row in read(path):
            if row['phase'] == 'lean':
                groups[row.get('case', row.get('exponent')),
                       row.get('projection', row.get('variant'))].append(row['wall_s'])
        for (case, v), values in groups.items():
            print(case, v, len(values), median(values))


def records(name):
    with (BASE/(name+'.csv')).open() as f:
        return list(csv.DictReader(f))


def family(path):
    if path.startswith('Papers/ssz-'):
        return 'binary morphisms'
    if path.startswith('Papers/thm'):
        return 'regular approximations to sumsets'
    if path in ('Papers/rs-walnut-code.txt', 'Papers/hsec6.txt'):
        return 'parity helpers in other papers'
    if path in ('Papers/tm.txt', 'Papers/rs.txt', 'Papers/periodd.txt', 'Papers/paperf.txt'):
        return 'sequence worksheets'
    return {'Papers/walnut-frob-proofs.txt': 'Frobenius numbers',
            '3squares-proofs.txt': 'three squares',
            'Papers/circ-pf-walnut.txt': 'circular exponents'}[path]


def questions(log):
    # A question can succeed by either method. Keep the full trial data
    # for failures and for comparisons with an individual fixed policy.
    result = {}
    for row in log:
        i = row['number']
        if i in result:
            old = result[i]
            for k in ('file', 'line', 'name', 'kind', 'root_sha256'):
                if k in old and k in row and old[k] != row[k]:
                    raise ValueError((i, k))
            if old['status'] == 'pass':
                continue
        result[i] = row
    return list(result.values())


def papers():
    coverage = records('coverage')
    print(f'\n{len(coverage)-2} files with extracted commands')
    for row in coverage[-2:]:
        print(row)
    policy, initial = [], {}
    for name in ('papers', 'chains'):
        short = read(name)
        cases = questions(short)
        print(f'\n{name}, 180 s · {len(short)} trials, {len(cases)} questions')
        print('trials by status and stage', dict(Counter((r['status'], r['stage']) for r in short)))
        for variant in (['auto', 'carry'] if name == 'papers' else ['inline']):
            data = [r for r in short if r['variant'] in ('both', variant)]
            print(variant, sum(r['status'] == 'pass' for r in data), 'of', len(data))
        policy.extend(r for r in short if r['variant'] != 'auto')
        for r in short:
            initial[r['number'], r['variant']] = r
    groups = defaultdict(list)
    for r in policy:
        groups[family(r['file'])].append(r)
    groups['all questions'] = policy
    groups['eval only'] = [r for r in policy if r['kind'] == 'eval']
    groups['closed'] = [r for r in policy if not r['tracks']]
    groups['no proof file yet'] = [r for r in policy if 'edges' not in r]
    for lo, hi in ((0, 10000), (10000, 50000), (50000, 100000), (100000, float('inf'))):
        groups[f'{lo} ≤ edges < {hi}'] = [r for r in policy if lo <= r.get('edges', -1) < hi]
    print('\nFixed policy (carry for isolated questions and inline for calls)')
    print('group                              passed/total  tables  true  false')
    for group, data in groups.items():
        ok = Counter(r['answer'] for r in data if r['status'] == 'pass')
        print(f'{group:35} {sum(ok.values()):2}/{len(data):2}       {ok["table"]:2} '
              f'{ok["true"]:5} {ok["false"]:6}')
    good = [r for r in policy if r['status'] == 'pass']
    print('median seconds among passes', {k: median(r[k] for r in good)
                                          for k in ('walnut_s', 'lean_s', 'wall_s')})
    print('stages', dict(Counter(r['stage'] for r in policy)))
    print('partial 900 s retries, closed sentences that finished')
    for new in read('retries'):
        r = initial[new['number'], new['variant']]
        if r['status'] != 'timeout':
            raise ValueError('unexpected retry')
        for key in ('file', 'line', 'name', 'kind', 'words', 'states', 'root_sha256', 'edges'):
            if key in r and key in new and new[key] != r[key]:
                raise ValueError((new['number'], key))
        if not new['tracks'] and new['status'] == 'pass':
            print(new['name'], new['wall_s'])


def intermediates():
    exact = records('intermediates')
    reuse = records('unions')
    if len(exact) != 52 or len(exact) != len(reuse):
        raise ValueError('incomplete sweep')
    rows = []
    for a, b in zip(exact, reuse):
        if any((a[k] or '0') != b[k] for k in a.keys() & b.keys()):
            raise ValueError('traversals disagree')
        rows.append({**a, **b})
    print('\nNicol and Frohme corpus')
    for data in (rows, list({r['sha256']: r for r in rows}.values())):
        print(len(data), 'inputs')
        for k in ('forward', 'reverse', 'basis', 'published_reverse_min', 'published_answer_min'):
            sizes = [int(r[k]) for r in data if r[k]]
            print(f'{k:25} {sum(n <= 1024 for n in sizes):2}/{len(sizes)} within 1024')
        print('exact reverse over, published reverse within',
              sum(int(r['reverse']) > 1024 >= int(r['published_reverse_min'])
                  for r in data if r['published_reverse_min']))
    completed_bases = {r['name']: r for r in rows if int(r['basis_cut']) == 0}
    outs = read('bases')
    if list(completed_bases) != [r['name'] for r in outs]:
        raise ValueError('missing answers')
    for r in outs:
        b = completed_bases[r['name']]
        if any(int(b[k]) != r[k] for k in ('basis', 'processed', 'refs', 'joins', 'widest')):
            raise ValueError('different decompositions')
        if r['dfa'] != r['published'] or r['dfa'] != int(b['published_answer_min']):
            raise ValueError('different output counts')
    binary = read('nfa')
    if [r['name'] for r in binary] != [r['name'] for r in rows if r['symbols'] == '2']:
        raise ValueError('missing binary file')
    for r in binary:
        path = BASE.parent/'standalone'/(r['name']+'.lean.gz')
        if sha256(gzip.decompress(path.read_bytes())).hexdigest() != r['sha256']:
            raise ValueError('different standalone file')
    candidates = {r['sha256'] for r in completed_bases.values()}
    print('reconstructed', len(outs), 'answers for', len(candidates), 'distinct inputs')
    if (BASE/'check-union.jsonl').exists():
        exports = read('export-union')
        checks = read('check-union')
        if len(checks) != len(candidates) or len(exports) != len(checks):
            raise ValueError('incomplete union check')
        if {completed_bases[e['name']]['sha256'] for e in exports} != candidates:
            raise ValueError('different union inputs')
        if any(any(e[k] != c[k] for k in e) for e, c in zip(exports, checks)):
            raise ValueError('different union source file')
        print('union checks', dict(Counter(r['status'] for r in checks)))


if __name__ == '__main__':
    controls()
    suite('direction')
    suite('carry')
    bulk()
    papers()
    intermediates()
