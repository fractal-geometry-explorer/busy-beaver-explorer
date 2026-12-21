"""stack = W's right side (exact, blank bottom), far = W's left side (window K + DFA of a left grammar)"""
import sys, time
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/py/pdsexit')
sys.path.insert(0, '/home/user/w5')
import pds
from pdsW import poststar_blank2, MP
from pdsdiag import shortest_stack
if __name__ == '__main__':
    lrx = open(sys.argv[1]).read() if sys.argv[1].endswith('.txt') else sys.argv[1]
    k = int(sys.argv[2])
    m = pds.Machine(MP, mirrored=True)
    F = pds.FarDFA(k, lrx)
    d = F.blank()
    far = '0'   # rest of l after its top cell, outward
    for a in reversed(far): d = F.push(d, a)
    t = time.time()
    rel, halts = poststar_blank2(m, k, 'B', d, '11' + '100100', F)
    print('K', k, 'DFA', F.nstates, 'rel', len(rel), 'halts', len(halts), '%.0fs' % (time.time() - t))
    for (dd, q, g) in sorted(halts)[:6]:
        print('  halt', dd, q, g, 'right stack (top first):', shortest_stack(rel, ('c', dd, q), g))
