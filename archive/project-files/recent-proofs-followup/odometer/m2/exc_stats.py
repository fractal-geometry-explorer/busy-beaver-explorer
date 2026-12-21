import sys, collections, m2exec as m
N=float(sys.argv[1])
s=m.blank_start(); kinds=collections.Counter(); near=[]
while s.steps<N:
    if m.drain(s): continue
    if not any(s.bits): kind='full'; 
    else:
        j=next(i for i,b in enumerate(s.bits) if b)
        z=[i for i in range(j+1) if s.ys[i]==0]
        kind='empty'
        i=z[0]
        # neighbours of the empty block i: y_{i-1}, y_{i+1}
        nb=min([s.ys[t] for t in (i-1,i+1) if 0<=t<len(s.ys)] or [None])
        near.append((s.steps,i,nb,len(s.bits)))
    kinds[kind]+=1
    m.exceptional(s)
print(kinds)
import math
late=[n for n in near if n[0]>1e15 and n[1]<n[3]-4]
print('empty-block events after 1e15:',len(late))
print('smallest neighbour block at an empty-block event after 1e15:',sorted(late,key=lambda n:n[2])[:8])
print('positions i of empty blocks:',collections.Counter(n[1] for n in late).most_common(12))
