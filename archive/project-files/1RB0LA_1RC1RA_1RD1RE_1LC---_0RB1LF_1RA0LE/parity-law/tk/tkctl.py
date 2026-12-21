import sys
sys.path.insert(0,'/tmp/w/ctl')
from explore import Auto, explore, path, delta
def load(fn):
    G={'Lf':set(),'Ln':set(),'Rf':set(),'Rn':set()}
    for line in open(fn):
        p=line.split()
        if p[0] in G: G[p[0]].add(p[1])
    return G
def mk(T):
    def inc(sym,c):
        if sym==1:
            if c in 'XY': return 'Y' if c=='X' else 'X'
            L=ord(c)-ord('a')+2
            return chr(ord('a')+L-1) if L<T else ('X' if L%2==0 else 'Y')
        else:
            if c in 'EO': return 'O' if c=='E' else 'E'
            L=int(c)+1
            return str(L) if L<T else ('E' if L%2==0 else 'O')
    return inc
def build(Gf,Gn,K,T,extra_near=None):
    inc=mk(T)
    s0=(('$',)*K,None); idx={s0:0}; st=[s0]; inward={}
    i=0
    while i<len(st):
        toks,op=st[i]
        for x in (0,1):
            if op is None:
                n = s0 if x==0 else (toks,(1,'a'))
            elif x==op[0]:
                n=(toks,(x,inc(x,op[1])))
            else:
                new=toks+(op[1],)
                if ''.join(new[-K:]) not in Gn: continue
                if new[-K-1]!='$' or True:
                    fg=''.join(new[-K-1:-1])
                    if fg!='$'*K and fg not in Gf and new[-2]!='$': continue
                n=(new[-K:],(x,'a' if x==1 else '1'))
            if n not in idx: idx[n]=len(st); st.append(n)
            inward[(i,x)]=idx[n]
        i+=1
    return Auto(inward,[0]),st
if __name__=="__main__":
    fn,K,T=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
    G=load(fn)
    AL,sl=build(G['Lf'],G['Ln'],K,T); AR,sr=build(G['Rf'],G['Rn'],K,T)
    S,h=explore(AL,AR,limit=2000000)
    print("states",len(sl),len(sr),"S",len(S),"fails",len(h))
    def sh(s): toks,op=s; return ''.join(toks)+'|'+('' if op is None else str(op[0])+':'+op[1])
    hs=sorted(h,key=lambda z:len(path(S,z[0])))
    for a,x in hs[:int(sys.argv[4]) if len(sys.argv)>4 else 1]:
        for c in path(S,a)[-25:]: print("%c %s   [%s]"%("ABCDEF"[c[0]],sh(sl[c[1]]).rjust(20),sh(sr[c[2]])))
        print("fail",x)
