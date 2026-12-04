import json,re
import os
R=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','..','holdouts')+'/'
RES=os.environ.get('EQV_RES','/mnt/project-files/notes/busycoq-eqv-scan-20261204/res.json')
FAM=os.environ.get('EQV_FAM','/mnt/project-files/notes/deepmind-compile/pr55-58/families-by-machine.json')
TM=re.compile(r'[01-][LR-][A-F-][01-][LR-][A-F-](?:_[01-][LR-][A-F-][01-][LR-][A-F-]){5}')
par={}
def f(x):
    par.setdefault(x,x)
    while par[x]!=x: par[x]=par[par[x]]; x=par[x]
    return x
def u(a,b,why,store):
    store.setdefault(frozenset((a,b)),set()).add(why); par[f(a)]=f(b)
known={}
rel=json.load(open(R+'related.json'))
for k in ('same_table','same_run','same_tapes'):
    for e in rel[k]: 
        ms=e['machines']
        for x in ms[1:]: u(ms[0],x,'related.'+k,known)
for e in rel['slowed']: u(e['slow'],e['fast'],'related.slowed',known)
for e in json.load(open(R+'reductions.json'))['together']:
    ms=e['machines']
    for x in ms[1:]: u(ms[0],x,'together',known)
res=json.load(open(RES)) if os.path.exists(RES) else {}
for h,v in res.items():
    for m in v.get('class',{}): u(h,m,'busycoq-eqv',known)
fam=json.load(open(FAM)) if os.path.exists(FAM) else {}
for h,v in fam.items():
    for m in TM.findall(' '.join(v)):
        if m!=h: u(h,m,'deepmind-note',known)
eq=open(R+'EQUIVALENCES.md').read()
mention={}
for line in eq.split('\n'):
    ms=list(dict.fromkeys(TM.findall(line)))
    for i in range(len(ms)):
        for j in range(i+1,len(ms)): mention.setdefault(frozenset((ms[i],ms[j])),'EQUIVALENCES.md')
def comp(a,b): return f(a)==f(b)
