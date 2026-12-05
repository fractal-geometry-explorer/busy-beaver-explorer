# tsv.py DIR OUT.tsv: one row per (machine, side, zone length) with halts/trials per family
# (obs0 = obs halts at zero shift of the end, i.e. with the tape length unchanged)
import sys, os, json, glob
fams = ['obs', 'obsu', 'mut1', 'mut3', 'mk', 'mkp', 'unif']
rows = ['machine\tside\tL\ttemplate_step\ttemplate_width\tdistinct_words\tword_samples\treached_min\t' + '\t'.join(fams) + '\tobs0']
for f in sorted(glob.glob(os.path.join(sys.argv[1], '*.json'))):
    r = json.load(open(f))
    for z in r['zones']:
        t = r['templates'][0 if z['side'] == 'L' else 1]
        F = z['fam']; cells = []
        for k in fams:
            v = F.get(k); cells.append('%d/%d' % (v['halt'], v['n']) if v else '')
        o = F.get('obs')
        o0 = '%d/%d' % (o['halt_by_shift'][8], o['shift_n'][8]) if o and 'shift_n' in o else ''
        rm = min((v['reached'] / v['n'] for v in F.values() if v['n']), default=0)
        rows.append('\t'.join(map(str, [r['machine'], z['side'], z['L'], t['step'], t['width'], z['distinct'], z['samples'], '%.2f' % rm] + cells + [o0])))
open(sys.argv[2], 'w').write('\n'.join(rows) + '\n')
