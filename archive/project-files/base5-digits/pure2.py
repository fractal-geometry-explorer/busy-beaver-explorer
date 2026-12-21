import sys, json
PY = "/home/user/busy-beaver-explorer/holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py"
sys.path.insert(0, PY); sys.path.insert(0, '/mnt/project-files/base5-digits')
import fast, frames
from b5 import b5
from fractions import Fraction as F
def tops(machine, base_event, P, R, LIFE=10**6, lifes=None):
    fr, fa, st = frames.info(machine)
    h, r, s = fast.run(machine, 10 ** 150)
    base = list(h.top[base_event][2])
    L = [base[0]] + [base[1 + j] + (lifes[j] if lifes else LIFE) * 18 * 5 ** j for j in range(P)]
    h2, o = fast.run_list(fa, L, 10 ** 100000, events=R)
    return [t[2] for t in h2.top], o
if __name__ == "__main__":
    P=int(sys.argv[3]); R=int(sys.argv[4])
    tp,o = tops(sys.argv[1], int(sys.argv[2]), P, R)
    def sh(x): return x if len(x)<40 else x[:16]+'..'+str(len(x))+'..'+x[-12:]
    for n,l in enumerate(tp):
        T=l[1:]
        lam=[float(F(T[j],18*5**j)) for j in range(max(0,P-3),len(T))]
        if n<24 or n>R-12: print(n,len(T),' '.join('%.4f'%x for x in lam))
