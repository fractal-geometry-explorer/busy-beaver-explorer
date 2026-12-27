from lists import *
import random,collections,re
random.seed(5)
def mk(spec):
    g=[]
    for t in spec:
        if isinstance(t,int): g+=[1]*t
        else: g.append({'|':0,'y':2,'x':3}[t])
    return tuple(g)
def nxt3(st):
    # iterate list steps until next z3 state or end
    out=[]
    for i in range(6):
        st=step(*st,maxm=3*10**6)
        if isinstance(st,str): return st,out
        out.append(str(st[0])+' '+rl(st[1]))
        if st[0]==3: return st,out
        if set(st[1])<={1}: return 'single',out
    return 'long',out
if __name__=='__main__':
    C=collections.Counter(); ex={}
    tail=sys.argv[1]   # 'x' or ''
    for it in range(int(sys.argv[2])):
        a=2*random.randint(10,40); c=random.randint(20,60); d=random.randint(20,60)
        spec=[a,'x','|',c,'x','|',d]+(['x'] if tail=='x' else [])
        r,out=nxt3((3,mk(spec)))
        sh=re.sub(r'\d+','n',out[-1]) if out else r
        key=(a%4,c%4,d%4)
        C[key,len(out),sh]+=1; ex.setdefault((key,len(out),sh),(spec,out))
    for k,v in sorted(C.items()): print(k,v,' '.join(map(str,ex[k][0])),'=>',' ; '.join(ex[k][1]))
    
