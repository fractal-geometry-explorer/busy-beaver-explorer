import sys, random, collections; sys.path.insert(0,'/home/user/work/port'); sys.path.insert(0,'/home/user/bbe/holdouts/1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE/py')
import vis14, closed
from cen14 import enc, isw, dec
def pj(L, E):
    """L = E[:3t] + J + enc(A): t maximal untouched words, A maximal aligned words at the end (gap side)."""
    p = 0
    while p < min(len(L), len(E)) and L[p] == E[p]: p += 1
    t = p // 3
    rest = L[3*t:]
    a = 0
    while 3*(a+1) <= len(rest) and rest[len(rest)-3*a-3:len(rest)-3*a] in ('000','100'): a += 1
    J = rest[:len(rest)-3*a]; A = dec(rest[len(rest)-3*a:]) if a else ''
    return t, J, A
if __name__ == '__main__':
    random.seed(int(sys.argv[2])); B = int(sys.argv[3]); cnt = collections.Counter(); seqs = collections.Counter()
    for k in range(int(sys.argv[1])):
        b = random.randint(0, 1)
        N = (1 << B) | random.getrandbits(B); n = N.bit_length() - 1; top = bin(N)[2:]; E = enc(top)
        seq = []
        for x in vis14.trace(N, n, 1, b, lim=10**6):
            if x[0] == 'phase': seq.append('ph'); continue
            if x[0] in ('END', 'HALT'): seq.append(x[0]); break
            t, J, A = pj(x[1], E)
            seq.append(f"{x[0]}:{J if len(J) < 12 else J[:5]+'..'+J[-4:]}/{len(A)}")
            if len(seq) > 14: break
        seqs[' '.join(seq)] += 1
    for s_, v in sorted(seqs.items(), key=lambda kv: -kv[1])[:int(sys.argv[4])]: print(v, s_)
