import pickle,sys; sys.path.insert(0,'.')
from law import runs, ulist
import os
L=pickle.load(open(os.environ.get('LOGS','/mnt/project-files/lone-top-identities/logs700.pkl'),'rb'))
def prefill_reads(N0,nl):
    rows=[]
    for k,lg in enumerate(L,1):
        R=runs(lg); low=[Js for n,Js in R if n==nl]
        for idx,(kind,b,a,info) in enumerate(lg):
            if kind=='tail' and a[0]==N0:
                nx=[e for e in lg[idx+1:] if e[0] not in('inc','gap')]
                if nx and nx[0][0]=='odd' and low:
                    rows.append((k,len(low[0])-1,nx[0][1][1]-N0,low[0]))
    return rows
