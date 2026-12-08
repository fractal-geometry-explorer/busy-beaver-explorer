# abstract model: items MSB-first after leading '1'; item = 'M' or (k,u,v) TM10 digit
from tm10 import dstr
def S(items,a,b):
    s=''
    for x in items: s+= '001' if x=='M' else dstr(x)
    return s+'10'*a+'000'+'10'*b
def Oz(t,u):
    out=[]
    for (x,y) in t:
        out.append((0,y,u)); u=x+1
    out.append((0,0,u)); return out
def Oout(os,A):  # os LSB-first list of (u,v) meaning d1 (u+1)(v+1); returns LSB-first digits
    (u,v),t=os[0],os[1:]
    return [(1,v+1,A)]+Oz(t,u+1)
def ins(P):
    if not P: return [(1,1,1)]
    x=P[-1]
    if x=='M': return P[:-1]+[(0,0,1)]
    if x[0]=='Y': return P[:-1]+[(1,x[1],1)]
    k,u,v=x
    if v>=1: return P[:-1]+[(k,u,v-1),'M']
    raise NotImplementedError('ins on v=0')
def step(items,a,b):
    """one sweep; returns (items,a,b,rule) or raises NotImplementedError"""
    it=list(items); i=len(it)-1; os=[]
    while i>=0 and it[i]!='M' and it[i][0]==1 and it[i][1]>=2 and it[i][2]>=1:
        os.append((it[i][1]-1,it[i][2]-1)); i-=1
    # now it[i] is the blocker (or i==-1 : TOP directly)
    if i>=0 and it[i]!='M' and it[i][0]==0 and it[i][2]>=1:
        k,u,v=it[i]
        new=[(1,u+1,v-1)]  # flipped (v may be 0 -> drop merges into next lower)
        low=[(0,x+1,y) for (x,y) in reversed(os)]
        res=it[:i]+new+low
        if v-1==0:
            # merge (10)^(u+1) into the next lower digit's u, or into a
            res=it[:i]; rest=low
            if rest: kk,uu,vv=rest[0]; res+= [(kk,uu+u+1,vv)]+rest[1:]; return res,a+1,b+2,'drop'
            else: return res,a+1+u+1,b+2,'drop-a'
        return res,a+1,b+2,'carry'
    if i>=0 and it[i]!='M' and it[i][0]==1 and it[i][1]==1:
        V=it[i][2]
        seg=Oout(os+[(0,V-1)],a)
        assert seg[-1]==(0,0,1)
        seg=seg[:-1]
        P=it[:i]
        tag='wall' if (P and P[-1]!='M' and P[-1][0]!='Y') else ('wall-M' if P and P[-1]=='M' else ('wall-Y' if P else 'wall-top'))
        return ins(P)+seg[::-1],b+3,1,tag
        raise NotImplementedError('wall below %r'%(it[j] if j>=0 else 'TOP'))
    if i>=0 and it[i]=='M' and i-1>=0 and it[i-1]!='M' and it[i-1][0]==1 and it[i-1][1]==1:
        V=it[i-1][2]; P=it[:i-1]
        return ins(P)+[(0,V,0)]+[(0,x+1,y) for (x,y) in reversed(os)],a+1,b+2,'WM'
    if i>=0 and it[i]=='M':
        j=i-1
        if j<0:
            raise NotImplementedError('M at top')
        seg=Oout(os,a)[::-1] if os else [(1,1,a)]
        if it[j]!='M' and it[j][0]==0 and it[j][2]>=1:
            k,u,v=it[j]
            return it[:j]+[(1,u+1,v)]+seg,b+3,1,'O-M0'
        if it[j]!='M' and it[j][0]==1 and it[j][1]>=2:
            k,u,v=it[j]
            low=[(0,u,v)]; jj=j-1
            while jj>=0 and it[jj]!='M' and it[jj][0]==1 and it[jj][1]>=2 and it[jj][2]>=1:
                low.insert(0,(0,it[jj][1],it[jj][2]-1)); jj-=1
            if jj>=0 and it[jj]!='M' and it[jj][0]==0 and it[jj][2]>=2:
                x,y=it[jj][1],it[jj][2]
                return it[:jj]+[(1,x+1,y-1)]+low+seg,b+3,1,'O-M1'
            if jj>=0 and it[jj]!='M' and it[jj][0]==1 and it[jj][1]==1:
                V=it[jj][2]; P=it[:jj]
                ds=[it[q] for q in range(jj+1,j+1)]  # U digits then X (all d1, u>=2)
                vs=[V]+[d[2] for d in ds]
                new=[(0,vs[q]-1 if q<len(ds) else vs[q],ds[q][1] if q<len(ds) else 0) for q in range(len(ds)+1)]
                return ins(P)+new+[(0,x+1,y) for (x,y) in reversed(os)],a+1,b+2,'WM1'
            raise NotImplementedError('O-M1 stop %r'%(it[jj] if jj>=0 else 'TOP',))
        raise NotImplementedError('M below %r'%(it[j],))
    if i>=0 and it[i]!='M' and it[i][0]==0 and it[i][2]==0 and it[i][1]>=1 and os:
        seg=Oout(os,a); assert seg[-1][:2]==(0,0)
        seg[-1]=(1,1,seg[-1][2])
        return it[:i]+[('Y',it[i][1]-1)]+seg[::-1],b+3,1,'O-Z'
    if i<0 and os:
        seg=Oout(os,a); assert seg[-1][:2]==(0,0)
        seg[-1]=(1,1,seg[-1][2])
        return seg[::-1],b+3,1,'O-top'
    raise NotImplementedError('blocker %r'%(it[i] if i>=0 else 'TOP',))

def normalize(items,a,b):
    it=list(items); changed=True
    while changed:
        changed=False
        if it and it[0]=='I': it[0]=(0,0,1); changed=True; continue
        if len(it)>=2 and it[0]==(1,1,0) and it[1]=='M': it[0:2]=[(0,0,1),(0,0,1)]; changed=True; continue
        for i,x in enumerate(it):
            if not (isinstance(x,tuple) and len(x)==3): continue
            if x[0]==1 and x[2]==0:
                if i+1<len(it) and isinstance(it[i+1],tuple) and len(it[i+1])==3:
                    k,u,v=it[i+1]; it[i:i+2]=[(k,u+x[1],v)]; changed=True; break
                if i+1==len(it):
                    a+=x[1]; it.pop(); changed=True; break
            if x[0]==1 and x[1]==0 and i>0 and isinstance(it[i-1],tuple) and len(it[i-1])==3:
                k,u,v=it[i-1]; it[i-1:i+1]=[(k,u,v+x[2])]; changed=True; break
    return it,a,b
_step=step
def step(items,a,b):
    r=_step(*normalize(items,a,b))
    return normalize(*r[:3])+(r[3],)
