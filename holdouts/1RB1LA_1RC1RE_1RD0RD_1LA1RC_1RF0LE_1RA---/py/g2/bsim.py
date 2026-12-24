"""Exact run-length simulator (port of msim.c, K=6, Python integers) for
1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---, with token-level load/dump."""
import sys
MACH="1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---"
K=24
TR={}
for i,s in enumerate(MACH.split('_')):
    for r in range(2):
        t=s[3*r:3*r+3]
        TR[(i,r)]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
_cache={}
def win(st,d,top,beh):
    key=(st,d,top,beh)
    if key in _cache: return _cache[key]
    lb,rb=(beh,top) if d else (top,beh)
    c=[int(x) for x in lb+rb]; p=K if d else K-1; k=0; res=None
    while 0<=p<2*K:
        if k>100000: res=3;break
        t=TR[(st,c[p])]
        if t is None: res=2;break
        c[p]=t[0]; p+=t[1]; st=t[2]; k+=1
    if res is None:
        far=(p>=2*K) if d else (p<0)
        res=0 if far else 1
    nl=''.join(map(str,c[:K])); nr=''.join(map(str,c[K:]))
    nt,nb=(nr,nl) if d else (nl,nr)
    _cache[key]=(res,st,nt,nb,k)
    return _cache[key]
Z='0'*K
class Sim:
    def __init__(s):
        s.L=[];s.R=[];s.st=0;s.d=1;s.steps=0;s.halted=False
    def top(s,S): return S[-1] if S else [Z,None]
    def push(s,S,v,c):
        if not S and v==Z: return
        if S and S[-1][0]==v: S[-1][1]+=c
        else: S.append([v,c])
    def pop1(s,S):
        if not S: return
        if S[-1][1]==1: S.pop()
        else: S[-1][1]-=1
    def step(s):
        """one macro step; returns True if the head entered a fresh blank block on the right"""
        F,B=(s.R,s.L) if s.d else (s.L,s.R)
        top,cnt=s.top(F); beh=s.top(B)[0]; fresh=cnt is None
        res,ns,nt,nb,k=win(s.st,s.d,top,beh)
        if res==3: raise Exception('loop')
        if res==2: s.steps+=k+1; s.halted=True; return False
        s.steps+=k
        if res==0:
            s.pop1(F); s.pop1(B); s.push(B,nb,1); s.push(B,nt,1)
            if ns==s.st and not fresh and cnt>=2:
                r2,ns2,nt2,nb2,k2=win(s.st,s.d,top,nt)
                if r2==0 and ns2==s.st and nt2==nt:
                    kk=cnt-1
                    assert F[-1][0]==top and F[-1][1]==kk
                    F.pop()
                    s.pop1(B); s.push(B,nb2,kk); s.push(B,nt2,1); s.steps+=kk*k2
            s.st=ns
        else:
            s.pop1(F); s.pop1(B); s.push(F,nt,1); s.push(F,nb,1); s.st=ns; s.d=1-s.d
        return fresh and F is s.R
# ---- tokens
WORD={'u':'101011','a':'10','1':'1','0':'0','w':'10101011'}
def tokens_of_runs(runs):
    """runs: list of (bits,count) left to right -> token list [(tok,count)] (greedy u, a, 1, 0)"""
    big=[];bits=[]
    for w,n in runs:
        if n>=100:
            big.append(n); bits.append(w*(200+10*(len(big)-1)))
        else: bits.append(w*n)
    t=''.join(bits); return big,t
def tok(t,big,strip):
    t=t.lstrip('0') if strip=='l' else t.rstrip('0')
    out=[];i=0;n=len(t)
    while i<n:
        if t.startswith('101011',i): k='u';i+=6
        elif t.startswith('10',i): k='a';i+=2
        else: k=t[i];i+=1
        if out and out[-1][0]==k: out[-1][1]+=1
        else: out.append([k,1])
    res=[];i=0
    while i<len(out):
        j=i
        while j+1<len(out) and out[j]==['a',1] and out[j+1]==['u',1]: j+=2
        if (j-i)//2>=3: res.append(['w',(j-i)//2]); i=j
        else: res.append(out[i]); i+=1
    out=res
    PER={'u':K//6,'a':K//2,'1':K,'0':K,'w':K//8}
    for e in out:
        if e[1]>=190*PER[e[0]]:
            per=PER[e[0]]; b=e[1]//per; i=round((b-200)/10)
            e[1]=e[1]+(big[i]-(200+10*i))*per
    return [tuple(e) for e in out]
def dump(s):
    bl,tl=tokens_of_runs(s.L); br,tr=tokens_of_runs(s.R[::-1])
    return tok(tl,bl,'l'),tok(tr,br,'r')
def show(toks): return ' '.join(k if c==1 else f'{k}^{c}' for k,c in toks)
def parse(txt):
    out=[]
    for x in txt.split():
        if '^' in x: k,c=x.split('^'); out.append((k,int(c)))
        else: out.append((x,1))
    return out
def chunk(toks,rev):
    """tokens -> stack of [block,count] growing away from the head. rev=True for the left side."""
    S=[];buf=''
    seq=toks[::-1] if rev else toks
    def push(v,c):
        if S and S[-1][0]==v: S[-1][1]+=c
        else: S.append([v,c])
    def flush():
        nonlocal buf
        while len(buf)>=K:
            b=buf[:K]; buf=buf[K:]; push(b[::-1] if rev else b,1)
    for k,c in seq:
        w=WORD[k]; w=w[::-1] if rev else w; p=len(w)
        if c*p<=60: buf+=w*c; flush(); continue
        sft=(-len(buf))%K
        stream=w*((sft+K)//p+2)
        buf+=stream[:sft]; flush(); assert buf==''
        blk=stream[sft:sft+K]; nb=(c*p-sft)//K; rem=(c*p-sft)-nb*K
        push(blk[::-1] if rev else blk,nb)
        buf=stream[sft+K:sft+K+rem] if rem else ''
        # stream after sft+nb*K bits has the same phase as after sft (K multiple of p)
        buf=stream[sft:sft+rem]
    if buf:
        buf+= '0'*(K-len(buf)); push(buf[::-1] if rev else buf,1)
    out=[]
    for v,c in S:  # stack bottom = far from head
        out.append([v,c])
    out.reverse()
    while out and out[0][0]==Z: out.pop(0)
    return out
def load(s,ltoks,rtoks,st,d):
    s.L=chunk(ltoks,True); s.R=chunk(rtoks,False); s.st=st; s.d=d
def is_ckpt(s):
    return s.st==0 and s.d==0 and len(s.R)==2 and s.R[1]==['000001',1] and s.R[0]==['111111',1] or False
if __name__=='__main__':
    s=Sim(); n=0; maxs=int(float(sys.argv[1])); every=int(sys.argv[2]) if len(sys.argv)>2 else 1
    while s.steps<maxs and not s.halted:
        if s.step():
            l,r=dump(s)
            if s.st==0 and s.d==0 and show(r)=='1^7':
                n+=1
                if n%every==0: print(n,s.steps,show(l)); 
