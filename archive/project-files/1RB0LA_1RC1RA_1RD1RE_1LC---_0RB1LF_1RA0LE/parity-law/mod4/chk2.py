import sys
sys.path.insert(0,'/tmp/w/ctl')
from explore import *
CAP=7
def inc(c): return c+1 if c<CAP else CAP-1  # CAP-1, CAP alternate keeps parity for c>=CAP-1
# state: (mode, rl, needsingle, prev0, c, pendoff, last4, flag)
#  mode 'B','O','Z'; rl: ones 1/2; zeros: exact up to 5 then ('m',len%4)
#  prev0: class of the 0-run just before current 1-run inward (to its right on tape): 'B' blank, 1 single, 'g' gap
#  c: cells since last defect left cell (None if none in this segment), capped with parity
#  pendoff: parity of offset pending a gap check (when a 0 follows a 1)
def zinc(rl):
    if isinstance(rl,int):
        return rl+1 if rl<5 else ('m',(rl+1)%4)
    return ('m',(rl[1]+1)%4)
def zmod(rl): return rl%4 if isinstance(rl,int) else rl[1]
def step(s,x):
    mode,rl,ns,prev0,c,pend,l4,flag=s
    l4n=(l4+(x,))[-4:]
    cn=None if c is None else inc(c)
    if mode=='B':
        if x==0: return s
        return ('O',1,False,'B',None,None,l4n,False)
    if mode=='O':
        if x==1:
            if rl==2: return None
            if prev0 not in ('B',1): return None
            # new defect: left cell is this one
            if c is not None:
                d=cn  # distance from previous defect left cell
                if d<5 or d%2==0: return None
            return ('O',2,False,prev0,0,None,l4n,flag)
        # x==0
        return ('Z',1,rl==2,prev0,cn, (c%2 if c is not None else None), l4n, (not (l4[-3:]==(1,0,1) and l4!=(1,1,0,1))) and not (rl==1 and prev0=='B'))
    # mode Z
    if x==0:
        if ns: return None
        nrl=zinc(rl)
        if rl==1 and pend is not None and pend%2==1: return None   # gap after segment: first-defect offset must be even
        return ('Z',nrl,False,prev0,None if rl==1 else c, None, l4n, flag)
    # x==1: zero run closes
    if rl==1:
        return ('O',1,False,1,cn,None,l4n,False)
    if zmod(rl)%2==1: return None
    if flag and zmod(rl)==0: return None
    return ('O',1,False,'g',None,None,l4n,False)
def build_G():
    s0=('B',0,False,'B',None,None,(0,0,0,0),False)
    idx={s0:0}; st=[s0]; G={}
    i=0
    while i<len(st):
        for x in (0,1):
            n=step(st[i],x)
            if n is None: continue
            if n not in idx: idx[n]=len(st); st.append(n)
            G[(i,x)]=idx[n]
        i+=1
    return G,st
if __name__=="__main__":
    G,st=build_G(); print(len(st))

_base_step=step
def step(s,x):
    core,sl,f0=s[:-2],s[-2],s[-1]
    n=_base_step(core,x)
    if n is None: return None
    mode,rl=core[0],core[1]
    nm=n[0]
    # gap closes: Z with rl>=2 -> O
    if mode=='Z' and x==1 and rl!=1:
        mod=rl%4 if isinstance(rl,int) else rl[1]
        return n+(1, mod==0)
    if mode=='B' and x==1: return n+(1,False)
    # a gap starts: second zero after a 1-run segment: segment ended with length sl-1 (the first 0 counted)
    if mode=='Z' and x==0 and rl==1:
        seglen=sl-1
        if f0 and seglen==3: return None
        return n+(0,False)
    if nm in ('O','Z') and sl>0:
        return n+(min(sl+1,9),f0)
    return n+(sl,f0)
def build_G():
    s0=('B',0,False,'B',None,None,(0,0,0,0),False,0,False)
    idx={s0:0}; st=[s0]; G={}
    i=0
    while i<len(st):
        for x in (0,1):
            n=step(st[i],x)
            if n is None: continue
            if n not in idx: idx[n]=len(st); st.append(n)
            G[(i,x)]=idx[n]
        i+=1
    return G,st
