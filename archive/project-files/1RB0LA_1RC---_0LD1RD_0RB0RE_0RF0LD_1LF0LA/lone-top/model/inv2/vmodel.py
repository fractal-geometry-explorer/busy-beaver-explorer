# value-level model of the lone-top counter vs jumpsim first-visit records (capcheck.py output)
import pickle,sys
def wv(w):
    v=0
    for d in w: v=4*v+d
    return v
def M(n): return (2*4**(n+1)-5)//3
def norm(word,d0):
    v=wv(word+[d0]); n=len(word)
    if word and word[0]==3: v-=3*4**n; n-=1
    return v,n
def count(v,n,I):
    """I incs; returns (v,n,flag)"""
    if v+I<=M(n): return v+I,n,''
    I-= M(n)-v; v=M(n)
    while n>=2 and I>=4**n:
        I-=4**n; n-=1; v=M(n)
    if I==0: return v,n,'max'
    if n<2: return None,n,'exhausted'
    flag='' if I>=2*n+5 else 'Tregion'
    return M(n)+I-3*4**n, n-1, 'desc'+flag
def event(v,n,g,nxt):
    z=g+1
    if nxt==(1,6):
        if z%2==0:
            K=(z-2)//2
            v1,n1,f=count(v,n,K)
            if v1 is None: return None,None,'exh'
            v2,n2,f2=count(v1,n1,1)
            if v2 is None: return None,None,'exh-last'
            return 4*v2,n2+1,f+f2+'d0=%d'%(v1%4)
        else:
            K=(z-1)//2
            v1,n1,f=count(v,n,K)
            if v1 is None: return None,None,'exh'
            return 4*(v1-2),n1+1,f+'odd'
    if nxt==(1,9) and z==6:
        return 64*v+208,n+3,'tail'
    return None,None,'other'
REC=pickle.load(open(sys.argv[1],'rb'))
ok=bad=0
for i in range(len(REC)-1):
    rnd,tp,w,d0,g,nxt,lr=REC[i]; r2=REC[i+1]
    if r2[0]!=rnd: continue
    v,n=norm(w,d0)
    pv,pn,f=event(v,n,g,nxt)
    rv,rn=norm(r2[2],r2[3])
    N={-1:'m',0:'0',1:'1',2:'2',3:'3'}
    s=lambda w,d:(''.join(N[x] for x in w)+'|'+N[d])[-40:]
    if pv is None: print('NOMODEL',rnd,s(w,d0),g,nxt,f,'->',s(r2[2],r2[3])); continue
    if (pv,pn)==(rv,rn): ok+=1; print('ok',rnd,s(w,d0),'g',g,f)
    else: bad+=1; print('BAD',rnd,s(w,d0),'g',g,nxt,f,'pred',pv,pn,'real',rv,rn,s(r2[2],r2[3]),'next odd' if (r2[4]+1)%2 else '')
print('ok',ok,'bad',bad)
