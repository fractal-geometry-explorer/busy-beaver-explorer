"""The words a clock-and-word machine's P-steps see along the phase-map orbit (cwmodel.py): for each of the first
N tick starts, the word and up to PMAX further P-steps from it.  Saves (set of words, list of words on which P
fails) with pickle.  usage: python3 collect.py MACHINE N PMAX OUT.pkl"""
import sys, os, collections
import os as _os
sys.path.insert(0,_os.path.join(_os.path.dirname(_os.path.abspath(__file__)),'..','..','py'))
import cwmodel
m=sys.argv[1]; N=int(sys.argv[2]); PMAX=int(sys.argv[3])
M=cwmodel.Model(m); c=M.c
o=M.start(); words=set(); fails=[]
def blocks(w):
    s=bytes(w).decode() if False else ''.join(map(str,w))
    return s
for i in range(N):
    if o[0]!='ts': print('END',o[:2]); break
    _,l,j,w,_=o
    W=bytes(w)
    for t in range(PMAX):
        words.add(W)
        r=c.P(W)
        if r[0]=='abn': fails.append(W); break
        pre,rr,cost=r
        W=(pre+W[rr:]).rstrip(b'\0')
    kind,info,o=M.next(l,j,w)
import pickle
pickle.dump((words,fails),open(sys.argv[4],'wb'))
print(len(words),len(fails))
