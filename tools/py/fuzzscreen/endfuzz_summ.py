# summ.py DIR: one row per (machine, side, L): distinct words, and halts/n per family
# (z = halts in the fuzzed zone, o = at the other end, b = in the bulk, r = trials whose head reached the zone)
import sys, os, json, glob
for f in sorted(glob.glob(os.path.join(sys.argv[1], '*.json'))):
    t = open(f).read().strip()
    if not t: print(os.path.basename(f), 'EMPTY'); continue
    r = json.loads(t); print('==', r['machine'], r.get('templates', ''))
    for z in r['zones']:
        row = []
        for k, v in z['fam'].items():
            s = '%s %d/%d' % (k, v['halt'], v['n'])
            if v['other'] or v['bulk']: s += '(o%d b%d)' % (v['other'], v['bulk'])
            if v['reached'] < v['n']: s += '[r%d]' % v['reached']
            row.append(s)
        hw = set(z['fam'].get('obs', {}).get('halt_words', []) + z['fam'].get('obsu', {}).get('halt_words', []))
        print(' %s%-2d hd=%-4s d=%-5d' % (z['side'], z['L'], z.get('head_dist', ''), z['distinct']), ' | '.join(row), ('HW:' + ','.join(sorted(hw)[:3])) if hw else '')
