import sys, time
from mkg import grammars
from gcheck import Check, BASE_RULES as BR
GL, GR, AL, AR = grammars(sys.argv[1:])
ch = Check(GL, GR, BR)
for m in 'RLJ':
    bad, names = ch.coverage(m)
    print('coverage', m, 'uncovered pairs', len(bad))
    for (a, b) in bad[:12]: print('    l=%s  r=%s' % (a or '(blank)', b or '(blank)'))
