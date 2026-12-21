import sys,pickle
sys.path.insert(0,'/tmp/inv/cl')
import ng2
from ng2 import D3
ZC=8; OC=40
def jdfa(E, r=2, L=1):
    idx={}; st=[]; delta=[]; F=set()
    def get(s):
        if s not in idx: idx[s]=len(st); st.append(s); delta.append(None)
        return idx[s]
    dead=get('X'); acc=get('A'); s0=get(('Z',0))
    i=0
    while i<len(st):
        s=st[i]
        if s in ('X','A'): delta[i]=[dead]*3; i+=1; continue
        if s[0]=='Z':
            n=s[1]
            row=[get(('Z',min(n+1,ZC))), get(('O',1,True)) if n in E else dead, dead]
        elif s[0]=='O':
            _,c,last=s
            okc = c>=r and (not last or c>=L)
            row=[get(('M',)) if okc else dead, get(('O',min(c+1,OC),last)), acc if okc else dead]
        else:
            row=[get(('M',)), get(('O',1,False)), dead]
        delta[i]=row; i+=1
    return ng2.minimize3(D3(delta,{acc},s0))
def check(J,label):
    ok=True
    for k,exp in ((2,1),(1,2)):
        tof=lambda t,exp=exp: J[exp] if (t[0]==('B',exp) and t[1][1]%2==1) else None
        for z in [('B',1),('E',1),('E',5),('E',9)]:
            Pk=ng2.pre3(tof,(('B',k),z))
            bad=ng2.minimize3(ng2.product3(J[k],Pk,lambda a,b:a and not b))
            ex=ng2.shortest(bad) if bad.F else None
            if ex is not None:
                ok=False; print(label,"K mod4",k,"Z",z,"NOT closed, e.g.",ex,flush=True); break
    print(label,"CLOSED" if ok else "not closed",flush=True)
    return ok
if __name__=="__main__":
    G,words=pickle.load(open('/tmp/inv/cl/grams2_m14.pkl','rb'))
    for L in (1,2,4,8,16):
        J={1:jdfa({2,3},2,L),2:jdfa({3,4},2,L)}
        print("L",L,"real accepted",{k:sum(J[k].acc(list(w)) for w in words[k]) for k in (1,2)},flush=True)
        check(J,f"L={L}")
