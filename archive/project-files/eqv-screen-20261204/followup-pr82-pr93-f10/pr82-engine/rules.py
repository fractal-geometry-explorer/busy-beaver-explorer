import random, itertools, collections, sys
def parse(s):
    t={}
    for i,g in enumerate(s.split('_')):
        for b in range(2):
            x=g[3*b:3*b+3]
            t[(chr(65+i),b)]=None if x[2] in '-' else (int(x[0]),1 if x[1]=='R' else -1,x[2])
    return t
def flip(s):
    return '_'.join(''.join(g[3*b:3*b+3].replace('L','x').replace('R','L').replace('x','R') if g[3*b+2]!='-' else g[3*b:3*b+3] for b in range(2)) for g in s.split('_'))
PSRC=parse('1RB1RA_1LC0RE_1LD1LB_1RA0LE_1RA0LF_0LB---')
OSRC=parse(flip('1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA'))
def D(n): return [1]+[1,1]*n+[0,0]
def S(n): return [1]+[0,1]*(1+n)
def PL(n): return [1,0]*(n+4)+[1,1]*n+S(0)+S(0)
def pw(w,k): return w*k
# config: (Lpushes list-of-words applied to base l, mode, Rwords)
# mode R: l {A}> [0100] r ; L: l <{B} [1] r ; J: l <{C} [100] r
MODE={'R':('A',True,[0,1,0,0]),'L':('B',False,[1]),'J':('C',False,[1,0,0])}
C=400
ANCHOR_L=[False]
def mat(lbase, lpush, mode, rwords, rbase):
    q,onR,pref=MODE[mode]
    L=list(lbase)  # near-head first
    for w in lpush: L=list(w)+L
    R=pref+[x for w in rwords for x in w]+list(rbase)
    tape=[0]*(2*C)
    c=C+60-(len(R)-len(rbase)) if not ANCHOR_L[0] else C-60+len(L)-len(lbase)
    for i,x in enumerate(R): tape[c+i]=x
    for i,x in enumerate(L): tape[c-1-i]=x
    h=c if onR else c-1
    return tape,h,q
def Oopt(tape,h,opt):
    q,b,j,dh=opt
    t=tape[:h+j]+[b]+tape[h+j:-1]
    return t,h+dh,q
OPTS=[(q,b,j,dh) for q in 'ABCDEF' for b in (0,1) for j in (-1,0,1,2) for dh in (-1,0,1)]
def run_match(M,start,targets,maxs=200000):
    t,h,q=start; t=t[:]
    tk={}
    for k,(tt,hh,qq) in targets.items(): tk.setdefault((hh,qq),[]).append((k,tt))
    found=set()
    for s in range(maxs+1):
        if (h,q) in tk:
            for k,tt in tk[(h,q)]:
                if tt==t and k not in found: found.add(k)
        if s==maxs: break
        if h<=1 or h>=len(t)-2: return found,'edge'
        tr=M[(q,t[h])]
        if tr is None: return found,'halt'
        t[h]=tr[0]; h+=tr[1]; q=tr[2]
    return found,'ok'
def rb(n): return [random.randint(0,1) for _ in range(n)]
RULES={}
def rule(name,f): RULES[name]=f
# each f(params) returns (lpushX, modeX, rwordsX, lpushY, modeY, rwordsY, lbase_override)
rule('right',lambda n,m,k,b:([], 'R',[D(n)], [S(n)],'R',[] ,None))
rule('left', lambda n,m,k,b:([S(n)],'L',[], [],'L',[D(n)],None))
rule('blank',lambda n,m,k,b:([], 'R',[[0,0,0]], [],'L',[D(0),D(0)],None))
rule('even', lambda n,m,k,b:([], 'R',[[1,1]*(1+n),[0,0]], [],'L',[D(1+n),[1,0]],None))
rule('restart',lambda n,m,k,b:([[1,1,1],[1,0]*(1+b)],'L',[], [[1,0]*(1+b)],'R',[],None))
rule('overflow2',lambda n,m,k,b:([[1,1],[1,0]*(1+b)],'L',[], [[1,1]*(1+b),[1,0]*2],'R',[[1]],'zero'))
rule('overflow1',lambda n,m,k,b:([[1],[1,0]*(1+b)],'L',[D(n)], [[1,1]*b,[1,0]*(n+2)],'R',[[1,0]],'zero'))
rule('collision',lambda n,m,k,b:([[0,0,1,1,0,1]],'L',[], [],'J',[[1,1,1,1]],None))
rule('leftJ',lambda n,m,k,b:([S(n)],'J',[], [],'L',[D(1+n)],None))
rule('turnB',lambda n,m,k,b:([[1,1]],'L',[D(n)], [[1,0]*(1+n)],'R',[],None))
rule('turnJ',lambda n,m,k,b:([[1,1,1],[1,0]*b],'J',[], [[1,0]*(1+b)],'R',[],None))
rule('finishP',lambda n,m,k,b:([S(0),[0,1],[1,0]*(1+b)],'L',[], [],'J',[D(1+b)],None))
rule('defect0',lambda n,m,k,b:([],'R',[[1,0],D(0),[1],[1,1]*m,[0]], [],'J',[[1,1,1,1],D(m),[1]],None))
rule('defect1',lambda n,m,k,b:([],'R',[[1,0],D(1),[1],[1,1]*m,[0]], [],'L',[D(0),D(0),D(1+m),[1]],None))
rule('defect2',lambda n,m,k,b:([],'R',[[1,0],D(2+n),[1],[1,1]*m,[0]], [S(0),S(0),[1,1]*n,[1,0]*(2+m)],'R',[[1]],None))
rule('defect_blank0',lambda n,m,k,b:([],'R',[[1,0],D(0),[0,0]], [S(0),[1,0,0,1]],'R',[],None))
rule('defect_blankS',lambda n,m,k,b:([],'R',[[1,0],D(1+n),[0,0]], [S(0),S(0),[1],[1,1]*n,[1,0]],'R',[],None))
rule('paired',lambda n,m,k,b:([],'R',[[1,0]*(2*k),D(n)], [S(0),[1,1,0,1]*k,[1,0]*n],'R',[],None))
rule('emptyR',lambda n,m,k,b:([],'R',[], [],'L',[D(0),D(0)],'rzero'))
rule('collide',lambda n,m,k,b:([],'R',[[1,0],D(0),D(0)], [],'J',[D(2),[1,0]],None))
rule('pairR',lambda n,m,k,b:([],'R',[[1,0],D(2+n),D(2+n)], [PL(n)],'R',[[1,0]],None))
def check(M, rname, trials=12, Oopts=None):
    res=None; status=collections.Counter()
    for tr in range(trials):
        n,m,k,b=random.randint(0,3),random.randint(0,3),random.randint(1,3),random.randint(0,3)
        lX,mX,rX,lY,mY,rY,ov=RULES[rname](n,m,k,b)
        lbase=rb(60); rbase=rb(60)
        if ov=='zero': lbase=[0]*60
        if ov=='rzero': rbase=[0]*60
        ANCHOR_L[0]=(ov=='rzero')
        X=mat(lbase,lX,mX,rX,rbase); Y=mat(lbase,lY,mY,rY,rbase)
        if M is PSRC:
            f,st=run_match(M,X,{'id':Y}); status[st]+=1
            ok = 'id' in f
            res = ok if res is None else (res and ok)
        else:
            # for every X option, which Y options reached
            d={}
            for ox in (Oopts or OPTS):
                if OQ.get(mX) and ox[0]!=OQ[mX]: continue
                start=Oopt(X[0],X[1],ox)
                targets={oy:Oopt(Y[0],Y[1],oy) for oy in OPTS if (not OQ.get(mY) or oy[0]==OQ[mY])}
                f,st=run_match(M,start,targets,maxs=20000)
                d[ox]=f
            res=d if res is None else {k:res[k]&d[k] for k in res}
    return res,status
OQ={}
if __name__=='__main__':
    random.seed(1)
    for r in RULES:
        print(r, check(PSRC,r))
