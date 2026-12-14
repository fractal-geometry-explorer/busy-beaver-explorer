"""The map F of lean/Chain.lean for 1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB, accelerated.

Repeated sweeps (empty environment, a gap of 3 or more, an odd sweep at `0 (10)^c 1`) are made k at a time, so
the node count n is exact but a run of 10^21 nodes takes minutes.  Returns (nodes, 'stuck'|'halt'|'running', info).
R1 = False gives F before 14 December (first stuck at node 98,042,679).  The environment is stored reversed
(e[-1] is the first block).  Checked: node 3*10^7 is D(7667001, 2848404) next to (1, 7629577), as in the README.

usage: python3 holdouts/1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB/py/orbitF.py NODES [old]
"""
import sys, collections
C = collections.Counter()
R1 = True
def run(maxnodes, A=1, B=0, kind='d', env=None, report=10**8, cover=None):
    e = [] if env is None else list(reversed(env))
    n = 0; nextrep = report
    it = 0
    while n < maxnodes:
        it += 1
        if it % 50000000 == 0: print(f'nodes {n:.3e} env {len(e)} blocks', flush=True)
        if kind == 'd':
            if A >= 3:
                if not e:
                    k = max(1,min((A-1)//2, int(maxnodes-n))); A -= 2*k; B += 2*k; n += k; C['d3_[]']+=1; continue
                g, c = e[-1]
                if g >= 3:
                    k = max(1,min((A-1)//2, (g-1)//2, int(maxnodes-n))); A -= 2*k; B += 2*k; e[-1] = (g-2*k, c); n += k; C['d3_g3']+=1; continue
                if g == 1:
                    if c >= 2:
                        k = max(1,min((A-1)//2, c//2, int(maxnodes-n))); A -= 2*k; B += 3*k; e[-1] = (1, c-2*k); n += k; C['d3_1c2']+=1; continue
                    if c == 1:
                        e.pop()
                        if not e: A -= 2; B += 3; n += 1; C['d3_11']+=1; continue
                        g2, c2 = e[-1]
                        if g2 >= 1: A -= 2; B += 3; n += 1; C['d3_11g']+=1; continue
                        # g2 == 0
                        e.pop()
                        if not e: A -= 2; B += c2+4; n += 1; C['d3_110']+=1; continue
                        g3, c3 = e[-1]
                        if g3 >= 1: e[-1] = (g3-1, c3); A -= 2; B += c2+4; n += 1; C['d3_110g']+=1; continue
                        if R1:  # r_g2, r_g1, r_g1', r_g0, r_g0' of lean/Chain.lean (14 December)
                            g3, c3 = e[-1]; nh = e[-2] if len(e) >= 2 else None
                            if c3 >= 2: e[-1] = (1, c3-2); A -= 2; B += c2 + 5; n += 1; C['g2']+=1; continue
                            if c3 == 1 and (nh is None or nh[0] >= 1): e.pop(); A -= 2; B += c2 + 5; n += 1; C['g1']+=1; continue
                            if c3 == 0 and nh is None: e.pop(); kind = 'p'; A -= 2; B += c2 + 5; n += 1; C['g0']+=1; continue
                            if c3 == 0 and nh[0] >= 5: e.pop(); e[-1] = (nh[0]-5, nh[1]); kind = 'p'; A -= 2; B += c2 + 5; n += 1; C['g0']+=1; continue
                        e.append((0, c2)); e.append((1, 1)); return n, 'stuck', ('d3', '(1,1)(0,c)(0,..)', A, B, e[::-1][:4])
                    # c == 0
                    if len(e) == 1:
                        e.pop(); kind = 'p'; A -= 2; B += 3; n += 1; C['d3_10']+=1; continue
                    g2, c2 = e[-2]
                    if g2 >= 5:
                        e.pop(); e[-1] = (g2-5, c2); kind = 'p'; A -= 2; B += 3; n += 1; C['d3_10g5']+=1; continue
                    if g2 == 3: return n+1, 'halt', ('d3_10_3', A, B, e[::-1][:4])
                    if g2 == 0 and c2 >= 1:
                        e.pop(); e.pop()
                        C['d3_100']+=1
                        if B % 2 == 1:
                            e.append((0, c2-1)); push(e, (A-1, B+2)); kind='d'; A, B = 1, 0
                        else:
                            e.append((0, c2-1)); e.append((2, B+1)); A, B = A-1, 0
                        n += 1; continue
                    return n, 'stuck', ('d3', f'(1,0)({g2},{"0" if c2==0 else "c"})', A, B, e[::-1][:4])
                if g == 2:
                    e.pop()
                    if not e: A -= 2; B += c+3; n += 1; C['d3_2']+=1; continue
                    g2, c2 = e[-1]
                    if g2 >= 1: e[-1] = (g2-1, c2); A -= 2; B += c+3; n += 1; C['d3_2g']+=1; continue
                    if c2 >= 2: e[-1] = (1, c2-2); A -= 2; B += c+4; n += 1; C['d3_20']+=1; continue
                    e.append((2, c)); return n, 'stuck', ('d3', f'(2,c)(0,{c2})', A, B, e[::-1][:4])
                return n, 'stuck', ('d3', f'head g={g}', A, B, e[::-1][:4])
            if A == 2:
                if not e: e.append((1, B+1)); A, B = 1, 0; n += 1; continue
                g, c = e[-1]
                if g >= 1: e[-1] = (g-1, c); push(e, (1, B+1)); A, B = 1, 0; n += 1; continue
                return n, 'stuck', ('d2', 'head g=0', A, B, e[::-1][:4])
            # A in {0,1}
            m = B + 3 if A == 1 else B + 2
            if not e: kind = 't'; A = m; n += 1; continue
            g, c = e[-1]
            if g >= 1:
                e[-1] = (g-1, c); kind = 't'; A = m; A = mkT(A, e); n += 1; continue
            return n, 'stuck', (f'd{A}', 'head g=0', A, B, e[::-1][:4])
        if kind == 't':
            # A holds n; mkT already applied
            if e and e[-1][0] == 2: return n+1, 'halt', ('t2', A, e[::-1][:4])
            if A >= 1:
                if not e: kind = 'd'; A, B = 2*A+2, 0; n += 1; C['t_[]']+=1; continue
                g, c = e[-1]
                if g >= 5: e[-1] = (g-4, c); kind = 'd'; A, B = 2*A+2, 0; n += 1; C['t_g5']+=1; continue
                if g == 0 and c >= 1: e[-1] = (1, c-1); kind = 'd'; A, B = 2*A-1, 0; n += 1; C['t_0']+=1; continue
            return n, 'stuck', ('t', f'n={A if A<2 else "n"} head {e[-1] if e else None}', A, None, e[::-1][:4])
        if kind == 'p':
            a, b = A, B
            if not e:
                if b % 2: e.append((a+1, b+2)); kind='d'; A, B = 1, 0; n += 1; continue
                if a >= 2: kind='d'; A, B = a-1, b+4; n += 1; continue
                return n, 'stuck', ('p', '[] even a<2', a, b, [])
            g, c = e[-1]
            if g >= 5:
                if b % 2: e[-1] = (g-3, c); push(e, (a+1, b+2)); kind='d'; A,B=1,0; n+=1; C['p_g5o']+=1; continue
                if a >= 2: e[-1] = (g-4, c); kind='d'; A,B=a-1,b+4; n+=1; C['p_g5e']+=1; continue
                return n, 'stuck', ('p', 'g>=5 even a<2', a, b, e[::-1][:4])
            if g in (3, 4) and b % 2:
                e[-1] = (g-3, c); push(e, (a+1, b+2)); kind='d'; A,B=1,0; n+=1; C[f'p_{g}o']+=1; continue
            return n, 'stuck', ('p', f'gap {g} {"odd" if b%2 else "even"}', a, b, e[::-1][:4])
    return n, 'running', (kind, A, B, tuple(e[::-1]))
def push(e, x):
    # canon/mergeHd: x in front; merge if next block has gap 1
    if e and e[-1][0] == 1:
        g, c = e.pop(); e.append((x[0], x[1] + c + 1))
    else: e.append(x)
def mkT(A, e):
    while e and e[-1][0] == 1:
        g, c = e.pop(); A += c + 1
    return A

if __name__ == "__main__":
    R1 = not (len(sys.argv) > 2 and sys.argv[2] == "old")
    N = int(float(sys.argv[1]))
    n, res, info = run(N)
    print(n, res, info if res != 'running' else info[:3] + (len(info[3]),))
    print(sorted(C.items()))
