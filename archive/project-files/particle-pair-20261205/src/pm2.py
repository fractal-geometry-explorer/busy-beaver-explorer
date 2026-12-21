import sys
sys.setrecursionlimit(10000)
from pm import W, cells_of, runcycle, Halt
PAD=2
def parse(cells):
    """cells start at the gadget's first cell. returns (gadget k, rest blocks with D-runs negative)"""
    out=[];k=0;g=None
    for x in cells:
        if x: k+=1; continue
        if g is None: g=k
        elif k==3:
            if out and out[-1]<0: out[-1]-=1
            else: out.append(-1)
        else: out.append(k)
        k=0
    assert k==0
    return g,out
def tocells(g,rest): return [1]*g+[0]+cells_of(rest)
MEMO={}
def local(left,right,cl):
    """left: 'G' cluster starts with the gadget, 'M' otherwise. right: 'pad' (fake runner after), 'frz' (D^PAD after), 'end'.
    returns (passes, body, dL, dR, steps)"""
    key=(left,right,cl)
    if key in MEMO: return MEMO[key]
    if left=='G': g,pre=cl[0],list(cl[1:])
    else: g,pre=4,[-PAD]+list(cl)
    post={'pad':[-PAD,2,-PAD],'frz':[-PAD],'end':[]}[right]
    rest=pre+post
    c=tocells(g,rest)
    fake=len(c)-(4*PAD+3) if right=='pad' else None
    out,n,shift,maxp=runcycle(c)
    g2,r2=parse(out)
    if right=='pad' and maxp<fake:
        res=(False,None,None,None,n)
        MEMO[key]=res; return res
    if left=='M':
        assert g2==4 and r2 and r2[0]<0, (left,right,cl,g2,r2)
        dL=-r2[0]-PAD; body=r2[1:]
    else:
        dL=0; body=[g2]+r2
    if right=='pad':
        assert len(body)>=3 and body[-1]==-1 and body[-2]==2 and body[-3]<0, (left,right,cl,body)
        dR=-body[-3]-PAD-1; body=body[:-3]
    elif right=='frz':
        if body and body[-1]<0: dR=-body[-1]-PAD; body=body[:-1]
        else: dR=-PAD
    else: dR=0
    res=(True,tuple(body),dL,dR,n)
    MEMO[key]=res
    return res
def split(g,rest):
    cls=[[0,[g]]]
    for b in rest:
        if b<0: cls.append([-b,[]])
        else: cls[-1][1].append(b)
    return cls
def cycle(g,rest):
    cls=split(g,rest)
    assert cls[-1][1], "tape ends with background"
    new=[]; carry=0; last=len(cls)-1; i=0
    global STAT; STAT=[0,0,0,0]  # sum n_i - padcosts, #M, #pad, gapcost
    while True:
        gap,cl=cls[i]; cl=tuple(cl); left='G' if i==0 else 'M'
        if i==last: right='end'; res=local(left,right,cl)
        else:
            res=local(left,'pad',cl)
            if not res[0]:
                # turning cluster: take the following tokens into the window until a gap >= 3 or the tape end
                win=list(cl); j=i+1
                while j<=last and cls[j][0]<3:
                    win+=[-cls[j][0]] if cls[j][0] else []; win+=cls[j][1]; j+=1
                right='frz' if j<=last else 'end'
                res=local(left,right,tuple(win)); i=j-1
            else: right='pad'
        _,body,dL,dR,n=res
        pc=0
        if left=='M': pc+=6*PAD+4*(PAD+dL); STAT[1]+=1
        if right=='pad': pc+=6*PAD+4*(PAD+dR+1); STAT[2]+=1
        STAT[0]+=n-pc
        if i>0: new.append(gap+carry+dL); STAT[3]+=6*gap+4*(gap+carry+dL)
        new.append(list(body)); carry=dR
        if right!='pad': break
        i+=1
    for j,(gap,cl) in enumerate(cls[i+1:]):
        new.append(gap+(carry if j==0 else 0)); new.append(cl)
    out=[]
    for x in new:
        if isinstance(x,int):
            if x>0:
                if out and out[-1]<0: out[-1]-=x
                else: out.append(-x)
            elif x<0: raise Exception("negative gap")
        else:
            for b in x:
                if b<0:
                    if out and out[-1]<0: out[-1]+=b
                    else: out.append(b)
                else: out.append(b)
    if out[0]<0: raise Exception("gadget vanished")
    # strip trailing zero-blocks artifacts? keep
    return out[0],out[1:]
