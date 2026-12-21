#!/usr/bin/env python3
"""Multi-form symbolic visit rules.  usage: symf.py MACHINE FORMS D CTX SOUT HC MAXP
FORMS e.g. CF (entry states), CTX e.g. 0 or - (empty), HC head cell 0/1 or - (none)."""
import sys
from symg import parse
def run(tm,forms,D,ctx,sout,h,form,prefix,maxn=3000):
    names=['x%d'%i for i in range(10)]
    left=list(ctx)+names; head=[] if h is None else [h]
    right=head+list(prefix); st=form; n=0; subs=''
    while True:
        if n>0 and st in forms and right==head and left[:D-1]==ctx:
            subs+='ABCDEF'[st]
            mv=left[:D]; left=left[D:]; right=mv[::-1]+head; st=sout
            continue
        if not right: return None
        c=right[0]
        if isinstance(c,str): return ('ctxread',)
        t=tm[(st,c)]
        if t is None: return ('halt',subs)
        w,d,ns=t
        if d=='R': left=[w]+left; right=right[1:]
        else: right=[left[0],w]+right[1:]; left=left[1:]
        st=ns; n+=1
        if left==names[1:]:
            ok = st==sout and right[0]==names[0] and right[1:D]==ctx[::-1] and right[D:D+len(head)]==head
            if ok: return ('ok',''.join(map(str,right[D+len(head):])),subs)
            return ('BAD',)
        if n>maxn: return ('long',)
def rules(tm,forms,D,ctx,sout,h,MAXP):
    out={}
    for f in forms:
        todo=[[0],[1]]
        while todo:
            p=todo.pop(0); r=run(tm,forms,D,ctx,sout,h,f,p)
            if r is None:
                if len(p)<MAXP: todo+=[p+[0],p+[1]]
                else: out[('ABCDEF'[f],''.join(map(str,p)))]=('UNRES',)
                continue
            out[('ABCDEF'[f],''.join(map(str,p)))]=r
    return out
if __name__=='__main__':
    tm=parse(sys.argv[1]); forms=[ord(c)-65 for c in sys.argv[2]]; D=int(sys.argv[3])
    ctx=[] if sys.argv[4]=='-' else [int(c) for c in sys.argv[4]]; sout=ord(sys.argv[5])-65
    h=None if sys.argv[6]=='-' else int(sys.argv[6])
    for k,v in rules(tm,forms,D,ctx,sout,h,int(sys.argv[7])).items(): print(*k,*v)
