import sys,pickle; sys.path.insert(0,'/mnt/project-files/notes/f05-margin-potential')
from lib import *
m, pk, s, p, n, q = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
top=pickle.load(open(pk,'rb'))['top']
out,r,h=run_from(fa_of(m), top[s][:p], n)
agree=0
for i,o in enumerate(out[:n]):
    t=top[s+1+i]
    # first index where they differ
    k=next((j for j in range(min(len(o),len(t))) if o[j]!=t[j]), min(len(o),len(t)))
    if k<q: print('event',s+1+i,'prefix agrees only to',k,'len',len(o),len(t)); break
    agree+=1
print(r,'agree on first',q,'blocks for',agree,'of',n,'events; real len',len(top[s]),'trunc',p)
