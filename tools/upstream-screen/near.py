import itertools,json,sys
new="""1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD 157
1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE--- 157
1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD--- 157
1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB 158
1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC 158
1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF 159
1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA 156
1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE 137
1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_---1RA 53
1RB1LB_1RC0RD_0LA1RE_0RF1LC_1LA0RB_---1LC 66
1RB0RE_1LC0LB_1RD0LB_1RF0LA_1RC---_0RA0LD 92
1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RB--- 102
1RB0LD_0RC0LE_1RD1RA_0RE1RF_1LF0RC_0LA--- 106""".split('\n')
new=[l.split() for l in new]
S="ABCDEF"
def parse(m):
    return [m[i*7+j*3:i*7+j*3+3] for i in range(6) for j in range(2)]
def ren(t,perm,mir):
    # perm: new name of old state i
    out=[None]*12
    for i in range(6):
        for j in range(2):
            x=t[i*2+j]
            if x=='---': y='---'
            else:
                d=x[1]; 
                if mir: d='L' if d=='R' else 'R'
                y=x[0]+d+S[perm[S.index(x[2])]]
            out[perm[i]*2+j]=y
    return out
op=open('open460.txt').read().split()
res=[]
perms=list(itertools.permutations(range(6)))
for m,pr in new:
    t=parse(m)
    vars_=[(ren(t,p,mi),p,mi) for p in perms for mi in (0,1)]
    for o in op:
        u=parse(o)
        best=99
        for v,p,mi in vars_:
            d=sum(1 for a,b in zip(v,u) if a!=b and not (a=='---' or b=='---'))
            # count undefined differences as differences too
            d=sum(1 for a,b in zip(v,u) if a!=b)
            if d<best: best=d;bp=(p,mi,p[0]==0)
        if best<=2: res.append((best,pr,m,o,bp))
for r in sorted(res): print(r[0],r[1],r[2],r[3],'startA' if r[4][2] else 'otherstart','mirror' if r[4][1] else '')
