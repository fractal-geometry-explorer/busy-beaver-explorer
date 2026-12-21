"""Token-level exact simulator for G = 1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB1LE (halt <=> D reads 0 with a 1 on its left).
Tape = L (tape order, L[-1] nearest head) + gadget + R (stored reversed: R[-1] nearest head).
Tokens: ('D',n) = 1 (11)^n 00 ; ('S',n) = 1 (01)^(n+1) ; ('b', bits) raw.
Modes: R: l A> 0100 r ; L: l <B 1 r (head on last cell of l) ; J: l <C 100 r.
"""
from g import T
def bits(t):
    k,v=t
    if k=='D': return '1'+'11'*v+'00'
    if k=='S': return '1'+'01'*(v+1)
    return v
class Halt(Exception): pass
def parse_right(s):
    out=[];i=0;n=len(s)
    while i<n:
        j=i
        if s[i]=='1':
            while j<n and s[j]=='1': j+=1
            k=j-i
            if k%2==1 and s[j:j+2]=='00':
                out.append(('D',(k-1)//2)); i=j+2; continue
        else:
            while j<n and s[j]=='0': j+=1
        if out and out[-1][0]=='b': out[-1]=('b',out[-1][1]+s[i:j])
        else: out.append(('b',s[i:j]))
        i=j
    return out
def parse_left(s):
    out=[];j=len(s)
    while j>0:
        m=0;i=j
        while i-2>=0 and s[i-2:i]=='01': i-=2; m+=1
        if m>=1 and i-1>=0 and s[i-1]=='1':
            out.append(('S',m-1)); j=i-1; continue
        if out and out[-1][0]=='b': out[-1]=('b',s[j-1]+out[-1][1])
        else: out.append(('b',s[j-1]))
        j-=1
    out.reverse(); return out
# exact step counts of the macro rules (measured & checked below)
def st_right(n): return 8*n+... if False else None
class Sim:
    def __init__(s):
        s.L=[]; s.R=[]; s.mode='X'; s.q='A'; s.dir=1; s.steps=0; s.cache={}; s.nraw=0; s.nrule=0
        s.log=None
    def window(s, W):
        lt=s.L[-W:] if W<len(s.L) else s.L[:]
        rt=s.R[-W:] if W<len(s.R) else s.R[:]
        return lt, rt[::-1]
    def raw(s):
        W=2
        while True:
            lt,rt=s.window(W)
            lb=''.join(map(bits,lt)); rbs=[bits(t) for t in rt]; rb=''.join(rbs)
            lend=len(lt)==len(s.L); rend=len(rt)==len(s.R)
            m=s.mode
            if m=='R': mid='0100'; pos=len(lb); q='A'
            elif m=='L': mid='1'; pos=len(lb)-1; q='B'
            elif m=='J': mid='100'; pos=len(lb)-1; q='C'
            else: mid=''; pos=len(lb)-(1 if s.dir<0 else 0); q=s.q
            key=(m,q,lb,mid,tuple(rbs),lend,rend)
            res=s.cache.get(key,0)
            if res==0:
                bnd={}; x=len(lb)+len(mid)
                for i,w in enumerate(rbs):
                    x+=len(w); bnd[x]=i+1
                lbn={}; x=0
                for i,t in enumerate(lt):
                    x+=len(bits(t)); lbn[x]=i+1
                res=s.rawsim(lb+mid+rb,pos,q,lend,rend,bnd,lbn); s.cache[key]=res
            if res is None: W*=2; continue
            break
        n,lp,rp,keep,mode,q,d,keepL=res
        if mode=='H': raise Halt(s.steps+n)
        del s.L[len(s.L)-len(lt):]; del s.R[len(s.R)-len(rt):]
        if keep is None: keep=len(rt)
        if keepL: s.L.extend(lt[:keepL]); lp=''
        s.L.extend(parse_left(lp))
        s.R.extend(rt[keep:][::-1]); s.R.extend(parse_right(rp)[::-1])
        s.mode=mode; s.q=q; s.dir=d; s.steps+=n; s.nraw+=1
        if s.log is not None: s.log.append((m,lb[-16:],mid+rb[:16],n,mode))
    def rawsim(s,t,pos,q,lend,rend,bnd,lbn):
        t=list(t); n=0; off=0; mx=pos; mn=pos
        while True:
            if pos<0:
                if not lend:
                    tt=''.join(t)
                    if q=='B' and tt[:1]=='1': return (n,'',tt[1:],None,'L',q,-1,0)
                    if q=='C' and tt[:3]=='100': return (n,'',tt[3:],None,'J',q,-1,0)
                    return (n,'',tt,None,'X',q,-1,0)
                t.insert(0,'0'); pos=0; off+=1
            if pos>=len(t):
                if not rend: return (n,''.join(t),'',None,'X',q,1,0)
                t.append('0')
            c=int(t[pos])
            if q=='D' and c==0 and pos>0 and t[pos-1]=='1': return (n,None,None,0,'H',None,None,0)
            w,d,q=T[(q,c)]; t[pos]=str(w); pos+=d; n+=1
            if pos>mx: mx=pos
            if pos<mn:
                mn=pos
                b=pos+1-off
                if b in lbn and b<len(t):
                    tt=''.join(t)
                    if q=='B' and tt[pos+1]=='1': return (n,tt[:pos+1],tt[pos+2:],None,'L',q,-1,lbn[b])
                    if q=='C' and tt[pos+1:pos+4]=='100': return (n,tt[:pos+1],tt[pos+4:],None,'J',q,-1,lbn[b])
            if q=='A' and pos>=0 and (t[pos:pos+4]==['0','1','0','0'] or (rend and pos+4>len(t) and (t[pos:]+['0']*4)[:4]==['0','1','0','0'])):
                b=pos+4-off
                if b in bnd and mx<=pos+3:
                    tt=''.join(t); return (n,tt[:pos],'',bnd[b],'R',q,1,0)
                if rend and b>=max(bnd.keys(),default=0) and '1' not in t[pos+4:]:
                    tt=''.join(t)+'0000'; return (n,tt[:pos],'',len(bnd),'R',q,1,0)
            if n>10**6: raise Exception('raw too long')
    def step(s):
        m=s.mode
        if m=='R' and s.R and s.R[-1][0]=='D':
            n=s.R.pop()[1]; s.L.append(('S',n)); s.steps+=SR(n); s.nrule+=1; return
        if m=='L' and s.L and s.L[-1][0]=='S':
            n=s.L.pop()[1]; s.R.append(('D',n)); s.steps+=SL(n); s.nrule+=1; return
        if m=='J' and s.L and s.L[-1][0]=='S':
            n=s.L.pop()[1]; s.R.append(('D',n+1)); s.mode='L'; s.steps+=SJ(n); s.nrule+=1; return
        s.raw()
    def tape(s):
        g={'R':'A>0100','L':'<B1','J':'<C100','X':'>'}[s.mode]
        return ''.join(map(bits,s.L))+g+''.join(map(bits,s.R[::-1]))
def measure():
    out={}
    for n in range(6):
        sm=Sim(); sm.mode='R'; sm.R=[('b','1')]*4+[('D',n)]; sm.L=[('b','1')]*4
        sm.raw(); out.setdefault('R',[]).append(sm.steps)
        assert sm.mode=='R' and sm.L[-1]==('S',n), (sm.L,sm.R)
        sm=Sim(); sm.mode='L'; sm.L=[('b','1')]*4+[('S',n)]; sm.R=[('b','1')]*4
        sm.raw(); out.setdefault('L',[]).append(sm.steps); assert sm.mode=='L' and sm.R[-1]==('D',n),(n,sm.L,sm.R)
        sm=Sim(); sm.mode='J'; sm.L=[('b','1')]*4+[('S',n)]; sm.R=[('b','1')]*4
        sm.raw(); out.setdefault('J',[]).append(sm.steps); assert sm.mode=='L' and sm.R[-1]==('D',n+1),(n,sm.L,sm.R)
    return out
if __name__=='__main__':
    print(measure())
SR=lambda n:6*n+3; SL=lambda n:2*n+5; SJ=lambda n:2*n+3
def full(s):
    """(tape string, head index, state)"""
    lb=''.join(map(bits,s.L)); rb=''.join(map(bits,s.R[::-1]))
    if s.mode=='R': return lb+'0100'+rb, len(lb), 'A'
    if s.mode=='L': return lb+'1'+rb, len(lb)-1, 'B'
    if s.mode=='J': return lb+'100'+rb, len(lb)-1, 'C'
    return lb+rb, len(lb)-(1 if s.dir<0 else 0), s.q
def direct(N):
    t={};p=0;q='A'
    for i in range(N):
        c=t.get(p,0); w,d,q=T[(q,c)]; t[p]=w; p+=d
    return t,p,q
def check(N):
    s=Sim()
    while s.steps<N: s.step()
    tape,h,q=full(s)
    t,p,qq=direct(s.steps)
    lo=min(min(t),p); hi=max(max(t),p)
    ds=''.join(str(t.get(i,0)) for i in range(lo,hi+1))
    # align: strip zeros
    a=tape; ah=h
    # compare stripped versions with head offsets
    def norm(x,hp):
        i=0
        while i<len(x) and x[i]=='0' and i<hp: i+=1
        x=x[i:]; hp-=i
        x=x.rstrip('0')
        return x,hp
    A=norm(a,ah); B=norm(ds,p-lo)
    return s.steps, A[0]==B[0] and A[1]==B[1] and q==qq, s.nraw, s.nrule
