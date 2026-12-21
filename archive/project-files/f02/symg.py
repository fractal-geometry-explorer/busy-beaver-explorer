#!/usr/bin/env python3
"""Symbolic visit rules for a general signature.  usage: symg.py MACHINE SIG MAXP   (MACHINE may be m:... for the mirror)
SIG = <SIN><D><ctx...><SOUT>[/h]: head at q in SIN, cells q-1.. hold ctx (D-1 cells), [cell q holds h and the stream
starts at q+1]; ends at q-D in SOUT with everything left of the stream restored."""
import sys
def parse(s):
    mir=s.startswith('m:'); s=s[2:] if mir else s
    tm={}
    for qi,q in enumerate(s.split('_')):
        for c,i in ((0,0),(1,3)):
            t=q[i:i+3]
            if t[0]=='-': tm[(qi,c)]=None
            else:
                d=t[1]
                if mir: d='L' if d=='R' else 'R'
                tm[(qi,c)]=(int(t[0]), d, ord(t[2])-65)
    return tm
def sig(s):
    h=None
    if '/' in s: s,hh=s.split('/'); h=int(hh)
    sin=ord(s[0])-65; sout=ord(s[-1])-65; D=int(s[1]); ctx=[int(c) for c in s[2:-1]]
    assert len(ctx)==D-1
    return sin,D,ctx,sout,h
def run(tm,S,prefix,maxn=2000):
    sin,D,ctx,sout,h=S
    names=['x%d'%i for i in range(8)]
    left=list(ctx)+names; head=[] if h is None else [h]
    right=head+list(prefix); st=sin; n=0; nsub=0
    while True:
        if n>0 and st==sin and right==head and left[:D-1]==ctx:
            mv=left[:D]; left=left[D:]; right=mv[::-1]+head; st=sout; nsub+=1   # nested visit on the unread rest
            # after the nested visit the stream is new; cells q-D..q-1 (+head) are as before
            continue
        if not right: return None
        c=right[0]
        if isinstance(c,str): return ('ctxread',)
        t=tm[(st,c)]
        if t is None: return ('halt',nsub)
        w,d,ns=t
        if d=='R': left=[w]+left; right=right[1:]
        else: right=[left[0],w]+right[1:]; left=left[1:]
        st=ns; n+=1
        if left==names[D-1+1-1+0:][ (0):] and False: pass
        if len(left)==len(names)-1 and left==names[1:]:
            # head is at q-D
            ok = st==sout and right[0]==names[0] and right[1:D]==ctx[::-1] and right[D:D+len(head)]==head
            if ok: return ('ok',''.join(map(str,right[D+len(head):])),nsub)
            return ('BAD','ABCDEF'[st],right[:D+2])
        if n>maxn: return ('long',)
if __name__=='__main__':
    tm=parse(sys.argv[1]); S=sig(sys.argv[2]); MAXP=int(sys.argv[3])
    todo=[[0],[1]]
    while todo:
        p=todo.pop(0); r=run(tm,S,p)
        if r is None:
            if len(p)<MAXP: todo+=[p+[0],p+[1]]
            else: print(''.join(map(str,p)),'UNRESOLVED')
            continue
        print(''.join(map(str,p)),*r)
