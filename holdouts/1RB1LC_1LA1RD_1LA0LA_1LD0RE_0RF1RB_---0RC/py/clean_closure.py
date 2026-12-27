"""The clean part of the word of 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC is closed under the rebuild, without a halt.

The clean part is what lies right of the raw material the left counter leaves: runs of 3, 5 and 9 with a few others,
up to the last run and the blank tape. Take a set F of windows of K runs ('$' after the last run) and the language of
all words, of any length, whose windows are all in F, entered on the left by any of the five streams (blocks.py).
`closed K` computes the windows of all rebuilt words, adds the new ones to F and repeats until nothing is new:

* forward: every (last K-1 runs, stream) that a word of the language can have at a run start;
* the last run is run on its stream until the visit that ends in B (a halt here would be reported);
* backward: the state of every block at that visit. How many times a block has sent the head on is kept exactly up to
  BD = 6 and otherwise only as a place in the period of its stream, so all large counts are covered at once;
* the head's return in A is run block by block, keeping the cells it can still come back to (24; going deeper is
  reported as an error), and the cells it leaves are read as runs, right to left.

If this ends, no word of the language halts before or at its rebuild, and its rebuilt word is again in the language,
apart from the runs at its left end that the head leaves unfinished. Exact Python computation, not a kernel proof.
It says nothing about the raw material to the left.

usage: python3 clean_closure.py closed [K]   (K = 3: seconds; K = 4: 15 s; K = 5: a minute)
       python3 clean_closure.py age [K AGE LAST]  a larger closed set, from material AGE or more rebuilds old (4 3 30)
       python3 clean_closure.py check [N]    N random words of the K = 3 language rebuilt by rebuild.py
"""
import collections
import os
import random
import sys
import time

import blocks as S
import rebuild as R

HERE = os.path.dirname(os.path.abspath(__file__))
END='$'
_thr={}
def thr(s,r):
    k=(s,r)
    if k not in _thr: _thr[k]=S.through(s,[1]*r+[0])
    return _thr[k]
class Bad(Exception): pass
_w={}
def ab(s,e,BD):
    """abstract count e of letters taken from stream s: exact up to BD, else its place in the period of s"""
    u,v=s
    return e if e<=max(BD,len(u)) else ('L',(e-1-len(u))%len(v))
def choices(s,r,e,BD):
    """possible (waiting cells, abstract count of arrivals) of block r under s after its e-th sending-on"""
    k=(s,r,e)
    if k in _w: return _w[k]
    if not isinstance(e,tuple):
        c,u=R.waiting(s,r,e);res={(c,ab(s,int(u),BD))}
    else:
        o=thr(s,r);lu,lv=len(o[0]),len(o[1])
        out,j,per=R.profile(s,r);res=set();n0=max(BD,lu)+1;n=n0
        while (n-1-lu)%lv!=e[1]: n+=1
        cnt=0
        while True:
            c,u=R.waiting(s,r,n);u=ab(s,int(u),BD);res.add((c,u));n+=lv;cnt+=1
            if n>len(out)+n0 and cnt>2*(len(out)-j)+2 and isinstance(u,tuple): break
            if cnt>20000: raise Bad('counts',s,r)
    _w[k]=sorted(res,key=str);return _w[k]
_top={}
def topsim(s,r):
    """last run r under stream s: (visits, m, cells after the visit that ends in B) or None for a halt"""
    k=(s,r)
    if k in _top: return _top[k]
    u,v=s;t=[1]*r;m=0;vis='';res=None
    while True:
        x=u[m] if m<len(u) else v[(m-len(u))%len(v)];m+=1;n0=len(t)
        c,ex,st=S.run_block(t+[0]*14,'L',ord(x)-65)
        if ex=='H': break
        c=list(c)
        while c and c[-1]==0:c.pop()
        t=c
        if len(t)>n0: vis+='B' if st==S.A else 'D'
        if st==S.A: res=(vis,m,tuple(t));break
        if m>60: raise Bad('top',s,r)
    _top[k]=res;return res
BUF=24
_ret={}
def ret(cells,buf,q,blank):
    """the returning head enters `cells` at the right end in state q, `buf` to the right. -> (exit state, tape)"""
    k=(cells,buf,q,blank)
    if k in _ret: return _ret[k]
    t=list(cells)+list(buf)+([0]*6 if blank else []);pos=len(cells)-1;st=q
    while pos>=0:
        if pos>=len(t): raise Bad('deep bounce',cells,buf,q)
        tr=S.TR[(st,t[pos])]
        if tr is None: raise Bad('HALT in the sweep',cells,buf,q)
        t[pos],d,st=tr;pos+=d
    _ret[k]=(st,tuple(t));return _ret[k]
def emit(o,cells,K,F,new,CAP):
    """feed cells right to left to the output parser. o=(partial run or None before the first 1, window of runs to the right)"""
    cur,win=o
    for c in reversed(cells):
        if cur is None:
            if c: cur=1
        elif c: 
            cur+=1
            if cur>CAP: raise Bad('long run',cur,win)
        else:
            w=(cur,)+win
            if w not in F: new.add(w)
            win=w[:K-1];cur=0
    return (cur,win)
def step(F,K,BD,starts,CAP=60,verbose=True):
    """post windows not in F."""
    pads=(END,)*(K-1)
    # forward graph: node (window of the K-1 runs to the left, stream at the right end)
    nxt=collections.defaultdict(list)
    for w in F: nxt[w[:-1]].append(w[-1])
    nodes=set();todo=[]
    for w in nxt:
        if END in w: continue
        for s in starts: 
            nodes.add((w,s));todo.append((w,s))
    rev=collections.defaultdict(set);ends=set()
    while todo:
        n=todo.pop();w,s=n
        for r in nxt[w]:
            if r==END: continue
            if (w[1:]+(r,END)) in F: ends.add((n,r))
            if all(x==END for x in nxt[w[1:]+(r,)]): continue
            s2=thr(s,r)
            if s2[0] in('silent','violation'): raise Bad(s2,s,r)
            m=(w[1:]+(r,),s2)
            rev[m].add((n,r))
            if m not in nodes:
                nodes.add(m);todo.append(m)
                if len(nodes)>400000: raise Bad('too many streams')
    new=set();seen=set();todo=[]
    streams=set(s for _,s in nodes);tops=collections.Counter()
    # words end: node n --r--> then END follows r
    if 1:
        for (n,r) in ends:
            t=topsim(n[1],r)
            tops[(S.show(n[1]),r,t[0] if t else 'HALT')]+=1
            if t is None: raise Bad('HALT at the top',n,r)
            vis,e,cells=t;e=ab(n[1],e,BD)
            # word = n..., last run r. the top cells are kept whole in the buffer
            st=(n,e,S.A,cells,(None,pads),True)
            if st not in seen: seen.add(st);todo.append((st,None))
    par={}
    while todo:
        st,_=todo.pop();n,e,q,buf,o,blank=st
        for (p,r) in rev.get(n,()):
            for c,e2 in choices(p[1],r,e,BD):
                q2,t=ret(c,buf,q,blank)
                t=t if not blank else t
                keep,out=t[:BUF],t[BUF:]
                # while the window still touches the blank end keep it marked
                bl=blank and len(t)<=BUF
                if blank and not bl: o2=emit(o,out,K,F,new,CAP)
                elif blank:
                    k2=list(keep)
                    while k2 and k2[-1]==0:k2.pop()
                    keep=tuple(k2);o2=o
                else: o2=emit(o,out,K,F,new,CAP)
                ns=(p,e2,q2,keep,o2,bl)
                if ns not in seen:
                    seen.add(ns);todo.append((ns,None))
                    if len(seen)>6000000: raise Bad('too many states',len(seen))
    return new,len(nodes),len(seen),streams,tops
def windows(w,K,lo=0):
    x=list(w[lo:])+[END]*(K-1)
    return {tuple(x[i:i+K]) for i in range(len(x)-K+1)}


def data_runs():
    path = os.path.join(HERE, '..', 'data', 'right_word_3.6e4095.txt')
    return [int(x) for line in open(path) if not line.startswith('#') for x in line.split()]


def real_words(n):
    """The words W after rebuilds 1..n (rebuild.epoch), and their lengths in cells."""
    w, out = [8], {}
    for k in range(1, n + 1):
        w = R.epoch(w)[1]
        out[k] = (w, sum(w) + len(w))
    return out


def old_part(words, k, age):
    """Index of the first run of word k that lies in cells written `age` rebuilds earlier."""
    w, cells = words[k]
    pos = 0
    for i, r in enumerate(w):
        if cells - pos <= words[k - age][1]:
            return i
        pos += r + 1


def cmd_age(K=4, age=3, last=30):
    """Close the set started from everything `age` or more rebuilds old in the real words 20..last, then look for
    windows of that age outside it in the next two words."""
    words, seeds = real_words(last + 2), set()
    for k in range(20, last + 1):
        seeds |= windows(words[k][0], K, old_part(words, k, age))
    F = closed(K, seeds=seeds)
    for k in (last + 1, last + 2):
        w = words[k][0]
        for a in range(age, age + 3):
            x = [tuple((w + [END] * K)[i:i + K]) for i in range(old_part(words, k, a), len(w))]
            print('epoch %d, age %d or more: %d of %d windows outside the set' % (k, a, sum(y not in F for y in x), len(x)))


def closed(K, BD=6, show=True, seeds=()):
    """The closed set of windows, started from the windows of the real clean word of 5,747 runs."""
    F = windows(data_runs(), K) | set(seeds)
    t0 = time.time()
    while True:
        new, nodes, states, streams, tops = step(F, K, BD, S.FIVE)
        if show:
            print('%d windows, %d new; %d (window, stream) pairs, %d states, %.0f s'
                  % (len(F), len(new), nodes, states, time.time() - t0), flush=True)
        if not new:
            if show:
                print('CLOSED: no halt. Streams in the word:', ' '.join(sorted(map(S.show, streams))))
                print('last run and stream reaching it:', ', '.join('%d under %s: %s' % (r, s, v)
                                                                   for s, r, v in sorted(tops)))
            return F
        F |= new


def cmd_check(n=2000, K=3):
    """Random words of the closed language, rebuilt exactly by rebuild.py: are the windows of the result in it?"""
    F, rnd = closed(K, show=False), random.Random(4)
    nxt = collections.defaultdict(list)
    for w in F:
        nxt[w[:-1]].append(w[-1])
    starts = [w for w in nxt if END not in w]
    done = bad = 0
    while done < n:
        w = list(rnd.choice(starts))
        while w[-1] != END and len(w) < 60:
            w.append(rnd.choice(nxt[tuple(w[1 - K:])]))
        if w[-1] != END or len(w) < 14:
            continue
        done += 1
        vis, new, _ = R.rebuild(w[:-1], rnd.choice(S.FIVE))
        if new is None or not windows(new, K, 8) <= F:      # the first runs are the unfinished left end
            bad += 1
            print('NOT IN THE LANGUAGE', vis, w, new)
    print('%d random words of the language: %d halted or left it' % (n, bad))
    return bad == 0


if __name__ == '__main__':
    arg = [int(a) for a in sys.argv[2:]]
    if sys.argv[1] == 'age':
        cmd_age(*arg)
        sys.exit(0)
    if sys.argv[1] == 'check':
        sys.exit(0 if cmd_check(*arg) else 1)
    closed(*(arg or [3]))
