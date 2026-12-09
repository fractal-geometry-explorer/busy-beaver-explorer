"""chunk model of 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD, the digit form on canonical lists
canonical chunk list: (word, n) = word (ba)^n, every adjacent token pair b a is a block pair.
A middle word a^i b^j is read as digits (greedy: ab, bb, a, b) with empty blocks between; an end word is digits + Ek."""
import re
from xmodel import norm, parse, tokens
def digits(w):
    out=[];i=0
    while i<len(w):
        if w.startswith('ab',i) or w.startswith('bb',i): out.append(w[i:i+2]); i+=2
        elif w[i] in 'ab': out.append(w[i]); i+=1
        else: return None
    return out
def split_end(w):
    j=w.find('E')
    if j<0: return None
    d=digits(w[:j]); return None if d is None else (d,w[j:])
# ends: what the carry or a b-turn does at the end token
END_CARRY={'E4':(0,[('b',0),('E1',0)]),'E1':(0,[('E3',0)])}     # all digits carried into the end: delta, output
END_B={'E4':(1,[('a',0),('E4',0)],True),'E3':(1,[('a',0),('E4',0)],False)}   # b digit right against the end
def sweep(cs):
    (l,p)=cs[0]
    if l=='aa': return 'Laa',[('<5>',p)]+cs[1:]
    if l=='<5>':
        if len(cs)>2 and cs[1][0]=='a' and cs[1][1]>=1: return 'L5',[('',p+1),('b',cs[1][1])]+cs[2:]
        if len(cs)==2 and cs[1]==('aE4',0): return 'L5E',[('',p+1),('bE4',0)]
        return None
    if l=='':
        return ('L0',[('bb',p-1)]+cs[1:]) if p>=2 else None
    if l=='bb':
        return ('Lbb',[('b',1),('ab',p-1)]+cs[1:]) if p>=2 else None
    if l!='b': return None
    # expand
    ex=[]
    for w,n in cs[1:-1]:
        d=digits(w)
        if d is None: return None
        ex+=[(x,0) for x in d[:-1]]+[(d[-1],n)]
    se=split_end(cs[-1][0])
    if se is None or cs[-1][1]!=0: return None
    ex+=[(x,0) for x in se[0]]; end=se[1]
    i=0
    while i<len(ex) and ex[i][0]=='bb': i+=1
    m=i
    lead='b'; tail=[]
    if i==len(ex):
        if end not in END_CARRY: return None
        d,out=END_CARRY[end]; rule='C'+end; tail=out
    else:
        t,y=ex[i]
        if t=='a': d,out=0,[('b',y)]
        elif t=='ab': d,out=0,[('bb',y)]
        elif t=='b' and y>=1: d,out=1,[('ab',y-1)]
        elif t=='b' and i==len(ex)-1:
            if end not in END_B: return None
            d,o,ovf=END_B[end]; out=o[:1]; tail=o[1:]
            if ovf: lead='aa'
            rule='B'+end
        else: return None
        if not tail: tail=[(end,0)]
        out=out+ex[i+1:]
        if t!='b' or y>=1: rule='T'+t
        tail=out+tail
    bumps=[1]*m+[d]
    new=[(lead,p+bumps[0])]+[('a',ex[j][1]+bumps[j+1]) for j in range(m)]+tail
    return rule+('+c' if m else ''), norm(new)
if __name__=='__main__':
    import sys,collections
    L=(parse(l) for l in open(sys.argv[1]) if not l.startswith('HALT'))
    start=int(sys.argv[2]); prev=None; cnt=collections.Counter(); bad=0; n=0
    for k,cs in L:
        if prev is not None:
            r=sweep(prev)
            if r is None or r[1]!=cs:
                bad+=1
                if bad<8: print('MISMATCH at',pk,prev,'->',cs,'model',r)
            else: cnt[r[0]]+=1
            n+=1
        if k>=start: prev=cs; pk=k
    print('checked',n,'sweeps, bad',bad); print(sorted(cnt.items()))
