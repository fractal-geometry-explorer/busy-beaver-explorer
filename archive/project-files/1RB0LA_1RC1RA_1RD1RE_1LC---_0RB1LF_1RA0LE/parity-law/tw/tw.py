import sys
sys.path.insert(0,'/tmp/w/ctl')
from explore import Auto, explore, path, delta
def cls1(): return 1
def inc(c,T):
    if isinstance(c,int):
        return c+1 if c+1<T else ('g',(c+1)%2)
    return ('g',1-c[1])
def gsym_R(tok):
    s,c=tok
    if s==1:
        if c==1: return '1'
        if c==2: return '2'
        return 'X'
    else:
        if c==1: return 'z'
        L = c if isinstance(c,int) else None
        par = (c%2) if isinstance(c,int) else c[1]
        return 'e' if par==0 else 'o'
GR={('Bk','1'):'A1',('Bk','2'):'A2',('A1','z'):'Z',('A1','e'):'E',('A2','z'):'Z2',('Z','1'):'A1',('Z','2'):'A2',('Z2','1'):'A1',('E','1'):'A1'}
def gsym_L(tok):
    s,c=tok
    par=(c%2) if isinstance(c,int) else c[1]
    if s==1: return 'ev' if par==0 else 'od'
    return 'z' if c==1 else 'zz'
GL={('Bk','ev'):'B',('B','z'):'S',('S','ev'):'B'}
def build(G,gsym,K,T,g0='Bk'):
    s0=(g0,(),None); idx={s0:0}; st=[s0]; inward={}
    i=0
    while i<len(st):
        g,win,op=st[i]
        for x in (0,1):
            if op is None:
                n = s0 if x==0 else (g,win,(1,1))
            elif x==op[0]:
                n=(g,win,(x,inc(op[1],T)))
            else:
                win2=win+(op,)
                g2=g
                if len(win2)>K:
                    out=win2[0]; win2=win2[1:]
                    key=(g,gsym(out))
                    if key not in G: continue
                    g2=G[key]
                n=(g2,win2,(x,1))
            if n not in idx: idx[n]=len(st); st.append(n)
            inward[(i,x)]=idx[n]
        i+=1
    return Auto(inward,[0]),st
def tokstr(t):
    s,c=t
    c = str(c) if isinstance(c,int) else ('E' if c[1]==0 else 'O')
    return ('1^' if s else '0^')+c
def sh(s,side):
    g,win,op=s
    toks=[tokstr(t) for t in win]+(['['+tokstr(op)+']'] if op else ['[]'])
    if side=='R': toks=toks[::-1]; return ' '.join(toks)+' |'+g
    return g+'| '+' '.join(toks)
if __name__=="__main__":
    KL,KR,T=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
    AL,sl=build(GL,gsym_L,KL,T); AR,sr=build(GR,gsym_R,KR,T)
    S,h=explore(AL,AR,limit=3000000)
    print("states",len(sl),len(sr),"S",len(S),"fails",len(h))
    hs=sorted(h,key=lambda z:len(path(S,z[0])))
    for a,x in hs[:int(sys.argv[4]) if len(sys.argv)>4 else 0]:
        for c in path(S,a)[-int(sys.argv[5]):]: print("%c %s   %s"%("ABCDEF"[c[0]],sh(sl[c[1]],'L').rjust(40),sh(sr[c[2]],'R')))
        print("fail",x)
