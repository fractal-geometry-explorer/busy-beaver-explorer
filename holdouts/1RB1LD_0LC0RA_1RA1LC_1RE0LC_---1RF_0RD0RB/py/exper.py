#!/usr/bin/env python3
"""Shift the arrival of the crossing 00 at the tail by deleting 2-10-6 triples ahead of it, and list the endings.

    g++ -O2 -o /tmp/rsim c/rsim.cpp
    /tmp/rsim 117001 /tmp/d.txt 117000 > /dev/null; grep '^T' /tmp/d.txt | cut -d' ' -f4- > /tmp/init117.txt
    python3 py/exper.py /tmp/init117.txt ahead 9000 66      # a 22-stretch: the ending has period 6 in the number deleted
    (same with tick 123000 and 12000 36 for a 27-stretch: period 5)
"""
import subprocess,sys,collections,os
def load(f): return open(f).read().split()
def region_end(r):
    j=len(r)
    while j>0 and r[j-1]=='1': j-=1
    return j
def find_dot(r,j): 
    for i in range(j-13,-1,-1):
        if r[i]=='.': return i
def find_triples(r,lo,hi,need):
    # rightmost-first search for a period-3 stretch of {2,6,10} of at least `need` triples inside [lo,hi)
    i=hi-1; best=None
    while i-3>=lo:
        if r[i]==r[i-3] and sorted(r[i-2:i+1])==['10','2','6']:
            k=i
            while k-3>=lo and r[k-3]==r[k]: k-=1
            if (i-k)//3>=need: return (k-2, i+1) if False else (k, i+1)
            i=k-1
        else: i-=1
    return None
def run(runs,ticks):
    open('/tmp/_rsim_init.txt','w').write(' '.join(runs))
    out=subprocess.run(['/tmp/rsim',str(ticks)],env=dict(os.environ,INIT='/tmp/_rsim_init.txt'),capture_output=True,text=True).stdout
    ev=[l for l in out.splitlines()]
    return ev
def outcome(ev):
    # first end event and the following start
    for a,b in zip(ev,ev[1:]):
        if a.startswith('end'):
            f=a.split(); g=b.split()
            w=a.split('word ')[1]
            if b.startswith('start'): return (f[4],w,g[4],int(g[2])-int(f[2]))
            return (f[4],w,b.split()[0],0)
    return ('none',ev[-1] if ev else '', '',0)
name,which,ticks,M=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4])
r=load(name); j=region_end(r); d=find_dot(r,j)
print('runs',len(r),'region',j,'dot at',d,'context',' '.join(r[d-2:d+4]))
if which=='ahead': seg=find_triples(r,d+10,j-30,M+10)
else: seg=find_triples(r,d+10,j-30,M+10)
print('triple stretch',seg,(seg[1]-seg[0])//3 if seg else None, ' '.join(r[seg[0]:seg[0]+6]))
tab=collections.Counter()
for m in range(M):
    rr=r[:seg[0]+3]+r[seg[0]+3+3*m:]
    ev=run(rr,ticks)
    o=outcome(ev)
    if any('HALT' in l for l in ev): o=('HALT',)+o
    tab[o]+=1
    print(m,o)
for k,v in sorted(tab.items()): print(v,k)
