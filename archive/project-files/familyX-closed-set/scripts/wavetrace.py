import sys; sys.setrecursionlimit(1000000)
T={'D':'1100','o':'0110','i':'0010'}
enc=lambda w:[int(c) for t in w for c in T[t]]
Pre='oDDoDDDDDoDDooDDoDooDoDoDDDoDDoDoooDDDDo'
LOG=[]
def ev(n,c,off,mark):
    """n visits at head of list c (absolute offset off). returns new list. logs calls at offset==mark"""
    c=list(c)
    if n==0: return c
    if off==mark: LOG.append((n,''.join(map(str,c[:12]))))
    def has(w): return c[:len(w)]==list(w)
    if len(c)<8: c=c+[0]*8
    if c[0]==1:
        if has([1,1,0,0]): return [1,1,0,0]+ev(2*n,c[4:],off+4,mark)
        if has([1,1,0,1,1,0,0]):
            s1=ev(1,c[7:],off+7,mark); s2=ev(1,[1,1,0]+s1,off+4,mark)
            return ev(n-1,[1,1,0,0]+s2,off,mark)
        raise Exception('halt %s'%c[:12])
    if c[1]==1:
        if has([0,1,1,0]): return ([0,0,1,0] if n%2 else [0,1,1,0])+ev(n//2,c[4:],off+4,mark)
        return ev(n-1,[0,0]+c[2:],off,mark)
    if c[2]==0: return ev(n-1,[0,1,1]+c[3:],off,mark)
    if c[3]==0: return ([0,1,1,0] if n%2 else [0,0,1,0])+ev((n+1)//2,c[4:],off+4,mark)
    if has([0,0,1,1,0]): r=ev(1,c[5:],off+5,mark); return ev(n-1,[0,1,1,0,0]+r,off,mark)
    if has([0,0,1,1,1,0,0]): r=ev(1,c[7:],off+7,mark); return ev(n-1,[0,1,1,0,1,1,0]+r,off,mark)
    raise Exception('halt %s'%c[:12])
def trim(c):
    while c and c[-1]==0: c=c[:-1]
    return c
def tok(c):
    c=c+[0]*((-len(c))%4); inv={v:k for k,v in T.items()}; s=''
    for k in range(0,len(c),4):
        x=''.join(map(str,c[k:k+4])); s+=inv.get(x,'['+x+']')
    return s
if __name__=='__main__':
    f=sys.argv[1]; I=sys.argv[2] if len(sys.argv)>2 else 'oooiiiiiiiiiioiii'
    w=Pre+f+I
    x=trim(ev(2047,enc(w)+[0]*64,0,-1))
    y=ev(1,[1,1,0]+x+[0]*64,0,-1); assert y[:4]==[1,1,0,0]; z=y[4:]
    print('z head',''.join(map(str,z[:12])))
    mark=3+4*(len(Pre)-1)   # z = 011 ++ enc(Pre[1:]) ++ enc(f)...
    LOG.clear()
    out=trim(ev(253952,z+[0]*64,0,mark))
    print('calls at f start:',LOG[:20], len(LOG))
    print(tok(out)[-40:])
