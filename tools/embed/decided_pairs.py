"""Screen outputs restricted to pairs of one open and one decided holdout.

Used for the 21 December 2026 rerun in holdouts/EMBEDDING_SCREEN.md. Statuses are read from
holdouts/*/status.json and bb6-*/status.json; machines decided since the first screens (4 December) are
listed in tools/embed/decided_since_dec04.txt.

    python3 decided_pairs.py raw j10_raw.json out.json [old_raw.json]   # join.py raw tape matches
    python3 decided_pairs.py aff aff10.json out.json ./tapeat           # affjoin.py stretched matches
"""
import collections, glob, json, os, subprocess, sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')


def statuses():
    st = {}
    for f in glob.glob(os.path.join(ROOT, 'holdouts', '*', 'status.json')) + \
            glob.glob(os.path.join(ROOT, 'bb6-*', 'status.json')):
        d = json.load(open(f))
        if d.get('machine'):
            st[d['machine']] = d.get('decision') or 'open'
    return st


def names():
    return {int(l.split()[0]): l.split()[1] for l in open(os.path.join(ROOT, 'holdouts', 'negative_results', 'BB6_holdouts_608.txt'))}


ST = statuses()
NM = names()
NEW = set(l.split()[0] for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'decided_since_dec04.txt'))
          if l.strip() and not l.startswith('#'))


def split(a, b):
    s = {ST.get(a, 'open'), ST.get(b, 'open')}
    if 'open' not in s or s == {'open'}:
        return None
    return (a, b) if ST.get(a, 'open') == 'open' else (b, a)


def raw(inp, out, old=None):
    oldn = {}
    if old:
        for p in json.load(open(old)):
            oldn[(p['A'], p['B'], p['mir'])] = p['n']
    rows = []
    for p in json.load(open(inp)):
        if p['A'] not in NM or p['B'] not in NM:
            continue
        od = split(NM[p['A']], NM[p['B']])
        if not od:
            continue
        rows.append(dict(open=od[0], decided=od[1], status=ST[od[1]], new=od[1] in NEW, mir=p['mir'], n=p['n'],
                         n_old=oldn.get((p['A'], p['B'], p['mir']), 0), maxspan=p['maxspan'], first=p['first'],
                         last=p['last']))
    rows.sort(key=lambda r: -r['n'])
    json.dump(rows, open(out, 'w'), indent=0)
    print(len(rows), 'open x decided pairs;', sum(r['new'] for r in rows), 'with a machine decided since 4 Dec')
    for r in rows[:30]:
        print(r['n'], r['n_old'], r['maxspan'], r['open'], r['decided'], r['status'], 'NEW' if r['new'] else '',
              r['mir'], r['first'][0], r['last'][0], r['last'][2])


def aff(inp, out, tapeat):
    rows, seen = [], set()
    for x in json.load(open(inp)):
        if x['A'] not in NM or x['B'] not in NM or x['same'] or x['n'] < 5:
            continue
        a, b = NM[x['A']], NM[x['B']]
        od = split(a, b)
        if not od or (a, b) in seen:
            continue
        seen.add((a, b))
        # rebuild the tape at the last shared event and count 1-run lengths that occur more than once
        o = subprocess.run([tapeat, a, str(x['last'][0])], capture_output=True, text=True, timeout=600).stdout
        c = collections.Counter(int(z[2:]) for z in o.split('\n')[1].replace('[H]', ' ').split() if z.startswith('1^'))
        rich = sum(1 for v in c.values() if v >= 2)
        rows.append(dict(open=od[0], decided=od[1], status=ST[od[1]], new=od[1] in NEW, n=x['n'], rich=rich,
                         runs=dict(c.most_common(4)), first=x['first'], last=x['last']))
    rows.sort(key=lambda r: (-r['n']))
    json.dump(rows, open(out, 'w'), indent=0)
    print(len(rows), 'open x decided stretched pairs (n >= 5); max shared events', max((r['n'] for r in rows), default=0),
          '; with >= 3 repeated 1-run lengths:', sum(r['rich'] >= 3 for r in rows))
    for r in rows[:30]:
        print(r['n'], r['rich'], r['open'], r['decided'], r['status'], 'NEW' if r['new'] else '', r['runs'])


if __name__ == '__main__':
    {'raw': raw, 'aff': aff}[sys.argv[1]](*sys.argv[2:])
