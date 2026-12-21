import sys, time, json
sys.path.insert(0, '/home/user/w5')
from mkg import grammars
from gcheck import Check, BASE_RULES as BR
GL, GR, AL, AR = grammars(sys.argv[1:])
t = time.time()
ch = Check(GL, GR, BR)
print('DFA sizes L', {m: ch.GL[m].D.n for m in 'RLJ'}, 'R', {m: ch.GR[m].D.n for m in 'RLJ'}, 'V', ch.V, '(P %d per %d)' % (ch.P, ch.per), '%.0fs' % (time.time()-t))
for m in 'RLJ':
    bad, names = ch.coverage(m)
    print('coverage', m, 'uncovered pairs', len(bad))
    for (a, b) in bad[:6]: print('    l=%s  r=%s' % (a or '(blank)', b or '(blank)'))
for r in BR:
    bad = ch.closure(r)
    if bad:
        print('closure FAIL', r['name'])
        for x in bad[:3]: print('   ', x)
print('%.0fs' % (time.time()-t))
