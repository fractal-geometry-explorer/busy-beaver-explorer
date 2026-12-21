import collections
ev=[]
for line in open('vis.txt'):
    if line[0] in 'SF': 
        if line[0]=='F': print(line)
        continue
    p=line.split()
    m=int(p[0]); kd=p[1]; vl,dl,val,nvl,cvl=map(int,p[2:7]); last=p[7]
    ev.append((m,kd,vl,dl,val,nvl,cvl,last))
print(len(ev))
print(collections.Counter(e[1] for e in ev))
# phases: segments between rebuilds
F=0; seq=[]; cnt=0
for i,e in enumerate(ev):
    F+=e[0]+1; cnt+=1
    if e[1] in 'ov':
        seq.append((i,e[1],F,cnt)); F=0; cnt=0
print(len(seq))
print(collections.Counter((s[2]) for s in seq).most_common(20))
# runs of F
import itertools
prev=None; runs=[]
for s in seq:
    if s[2]!=prev: runs.append([s[2],1,s[0]]); prev=s[2]
    else: runs[-1][1]+=1
print(len(runs)); print(runs[:60])
