import json, sys, emu, collections
ids = {int(l.split()[0]): l.split()[1] for l in open('/mnt/project-files/BB6_holdouts_608.txt')}
dec = json.load(open(sys.argv[1]))
dj = json.load(open('/tmp/dec.json'))
good = []
reasons = collections.Counter()
for d in dec:
    M, N = ids[d['M']], ids[d['N']]
    TM = emu.parse(M); TN = emu.parse(N)
    if d['mir']: TN = emu.mirror(TN)
    for (tb, sb, side, ta, sa, span) in d['ex']:
        e = 'L' if side == 1 else 'R'
        if d['mir']: pass  # N config mirrored: N arrived from the mirrored side, same e in mirrored frame
        ok, sig, why, mm = emu.check(TM, TN, d['k'], d['w'], ((sa, e), sb))
        if ok:
            good.append(dict(d, Mname=M, Nname=N, Mdec=dj.get(M), Ndec=dj.get(N), tb=tb, ta=ta, sig={f'{"ABCDEF"[q]}{e}': "ABCDEF"[v] for (q, e), v in sig.items()}, inner=mm)); break
        reasons[why.split(' N(')[0]] += 1
print(reasons)
for g in good:
    print(g['k'], format(g['w'], f"0{g['k']}b"), g['mir'], 'SELF' if g['M']==g['N'] else '', g['Mname'], g['Mdec'], '<-', g['Nname'], g['Ndec'], 'tb', g['tb'], 'ta', g['ta'], g['inner'], g['maxspan'])
json.dump(good, open(sys.argv[2], 'w'), indent=1)
