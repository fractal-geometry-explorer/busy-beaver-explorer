import sys; sys.path.insert(0,'.')
from gctl import *
def inc(c): return c+1 if c < 9 else 7
class G1(Grammar):
    def __init__(s, track=True, rz=3):
        s.track=track; s.rz=rz
        s.init = {('L0',)}
        s._all = [('L0',)] + [(k, c) for k in ('P','Pm','Q','Qm') for c in range(0, 10)] + \
                 [('R', b, z) for b in (0,1) for z in range(0, rz+1)]
        s.fin = {q for q in s._all if q[0] in ('R',)}
    def allstates(s): return s._all
    def delta(s, q, x):
        k = q[0]; out = set()
        T = (lambda c: inc(c)) if s.track else (lambda c: 1)
        if k == 'L0':
            if x == 0: out |= {('L0',), ('Pm', 0)}
            if x == 1: out |= {('Q', 0), ('Qm', 0)}
        elif k == 'Pm':
            if x == 1: out.add(('P', T(q[1])))
        elif k == 'P':
            if x == 0: out.add(('Pm', q[1]))
            if x == 1 and q[1] >= 1: out.add(('Qm', 0))
        elif k == 'Qm':
            if x == 1: out.add(('Q', T(q[1])))
        elif k == 'Q':
            if x == 1: out.add(('Qm', q[1]))
            if x == 0: out.add(('Pm', 0))
        elif k == 'R':
            b, z = q[1], q[2]
            if x == 0 and z < s.rz: out.add(('R', 0, z+1))
            if x == 1 and b == 0: out.add(('R', 1, 0))
        # jump into the R region from counter states (not mid)
        if k in ('L0','P','Q'):
            if x == 0: out.add(('R', 0, 1))
            if x == 1: out.add(('R', 1, 0))
        return out
if __name__ == '__main__':
    K = int(sys.argv[1]); rz = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    MM='1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA'
    N = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    sc = simulate(MM, N) if N else None
    if sc: print('start', 'ABCDEF'[sc[0]], ''.join(map(str, reversed(sc[1]))), '|', ''.join(map(str, sc[2])))
    res = search(MM, G1(rz=rz), K, maxS=1_000_000, startcfg=sc)
    why, AL, AR, par, halts, viol = res
    print(why, len(halts), len(viol))
    if viol:
        side, c, x = viol[0]
        for cc in path(par, c)[-25:]: print('%-40s %s %s' % (show(cc[1]), 'ABCDEF'[cc[0]], show(cc[2])))
        print('viol', side, 'read', x)
    elif halts:
        for cc in path(par, halts[0])[-40:]: print('%-40s %s %s' % (show(cc[1]), 'ABCDEF'[cc[0]], show(cc[2])))
