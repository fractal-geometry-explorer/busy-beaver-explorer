"""python3 stall_check.py: the R03 stall-halt tapes stall-halt tapes (item 20 thread, 14 Dec), mirrored into the trio's table.
R03 machine 1RB0LC_1RC0RA_1LA0LD_1LE0RB_X1LF_0LA--- is this table mirrored, with R03 states A,B,C = trio states B,C,A.
R03 tape: head on the first cell, state A:  (01)^2 00110 (01)^a 0010011001110 (0011001)^(k+1), blank elsewhere.
Mirrored: (1001100)^(k+1) 0111001100100 (10)^a 01100 1010, head on the last cell, state B.
Prints, for each machine of the trio, a in 0..6 and k in 0..2, the step of the halt (None: no halt in 10^5 steps)."""
import sys

M = {'LC': '1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---', 'LD': '1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---',
     'RA': '1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---'}


def parse(m):
    T = []
    for g in m.split('_'):
        T.append([None if g[3 * r] == '-' else (int(g[3 * r]), 1 if g[3 * r + 1] == 'R' else -1, ord(g[3 * r + 2]) - 65)
                  for r in range(2)])
    return T


for v in ['LC','LD','RA']:
    T=parse(M[v]); res=[]
    for a in range(0,7):
        for k in range(3):
            s='1001100'*(k+1)+'0111001100100'+'10'*a+'01100'+'1010'
            tape={i:int(c) for i,c in enumerate(s)}; p=len(s)-1; st=1; h=None
            for i in range(10**5):
                tr=T[st][tape.get(p,0)]
                if tr is None: h=i; break
                tape[p]=tr[0]; p+=tr[1]; st=tr[2]
            res.append((a,k,h))
    print(v, ' '.join(f'a={a},k={k}:{h}' for a,k,h in res))
