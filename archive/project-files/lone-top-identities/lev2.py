# split a packet's gaps into levels: level boundaries at leads; level sizes from the block scale
import sys; sys.path.insert(0,'.')
from rc import *
from gram import segs, lg4
def tokens(W):
    out=[];i=0
    while i<len(W):
        if W[i:i+4]==TAIL: out.append('T'); i+=4; continue
        a,b=W[i]
        if a==0: out.append(b)
        i+=1
    return out
def isdesc(g):
    x=g+2; k=lg4(x); return x==2*4**k
def levels(W):
    """returns list of (lead, [blocks]) up to the first descent token run"""
    t=tokens(W); L=[]; cur=None; prevk=None
    for g in t:
        if g=='T': L.append(('TAIL',)); cur=None; prevk=None; continue
        k=lg4(g)
        if isdesc(g) and g>=6 and (prevk is None or k<=prevk): 
            if L and L[-1][0]=='desc': L[-1][1].append(k)
            else: L.append(('desc',[k]))
            prevk=k; continue
        prevk=None
        if cur is not None and abs(k-cur[2])<=2:
            cur[1].append(g)
        else:
            cur=[g,[],None]; L.append(('lev',cur))
            continue
        if cur[2] is None: pass
    return L
