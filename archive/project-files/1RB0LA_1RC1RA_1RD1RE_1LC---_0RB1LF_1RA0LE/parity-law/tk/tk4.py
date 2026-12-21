import sys
sys.path.insert(0,'/tmp/w/ctl')
from explore import Auto, explore, path, delta
def load(fn):
    G={'Lf':set(),'Ln':set(),'Rf':set(),'Rn':set()}
    for line in open(fn):
        p=line.split()
        if p[0] in G: G[p[0]].add(p[1])
    return G
def mkinc(T):
    def inc(sym,c):
        if sym==1:
            if c in 'PQRS': return 'PQRS'[('PQRS'.index(c)+1)%4]
            L=ord(c)-ord('a')+2
            return chr(ord('a')+L-1) if L<T else 'PQRS'[L%4]
        else:
            if c in 'EFGH': return 'EFGH'[('EFGH'.index(c)+1)%4]
            L=int(c)+1
            return str(L) if L<T else 'EFGH'[L%4]
    return inc
MISS=[]
def build(Gf,Gn,K,T,side):
    inc=mkinc(T)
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
                ng=''.join(new[-K:])
                if ng not in Gn: MISS.append((side,'n',ng)); continue
                fg=''.join(new[-K-1:-1])
                if new[-2]!='$' and fg not in Gf: MISS.append((side,'f',fg)); continue
                n=(new[-K:],(x,'a' if x==1 else '1'))
            if n not in idx: idx[n]=len(st); st.append(n)
            inward[(i,x)]=idx[n]
        i+=1
    return Auto(inward,[0]),st
def sh(s): toks,op=s; return ''.join(toks)+'|'+('' if op is None else str(op[0])+':'+op[1])
if __name__=="__main__":
    fn,K,T=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
    G=load(fn)
    AL,sl=build(G['Lf'],G['Ln'],K,T,'L'); AR,sr=build(G['Rf'],G['Rn'],K,T,'R')
    S,h=explore(AL,AR,limit=3000000)
    print("states",len(sl),len(sr),"S",len(S),"fails",len(h))
    hs=sorted(h,key=lambda z:len(path(S,z[0])))
    for a,x in hs[:int(sys.argv[4]) if len(sys.argv)>4 else 0]:
        for c in path(S,a)[-int(sys.argv[5]):]: print("%c %s   [%s]"%("ABCDEF"[c[0]],sh(sl[c[1]]).rjust(20),sh(sr[c[2]])))
        print("fail",x)
