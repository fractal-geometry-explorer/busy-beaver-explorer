import sys,pickle; sys.path.insert(0,'.')
from fastabs import fstep
TH=2**30; H=2**700
it,a,b=pickle.load(open('abs_A_5000.pkl','rb'))
def cutidx(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
def trim(it,a,b):
    c=cutidx(it)
    if c is None: return it,a,b
    return it[:c]+[(1,H,H)], max(a,H+(a&1)), max(b,H+(b&1))
def canon(x):
    if not(isinstance(x,tuple) and len(x)==3): return x
    return (x[0],)+tuple('BIG' if y>=TH else y for y in x[1:])
T=trim(list(it),a,b); U=(list(it),a,b); bad=0; nd=[0,0]; su=st=0
for n in range(int(sys.argv[1])):
    *U,ru,ku=fstep(*U); su+=ku
    while ru in ('drop','drop-a'): *U,ru,ku=fstep(*U); su+=ku; nd[0]+=1
    *T,rt,kt=fstep(*T); T=list(trim(*T)); st+=kt
    while rt in ('drop','drop-a'): *T,rt,kt=fstep(*T); T=list(trim(*T)); st+=kt; nd[1]+=1
    ct=len(T[0])-1
    cu=[canon(x) for x in U[0][:ct]]; cT=[canon(x) for x in T[0][:ct]]
    if cu!=cT or ru!=rt:
        bad+=1
        if bad<4:
            i=next((i for i in range(ct) if cu[i]!=cT[i]),None)
            print('n',n,'rules',ru,rt,'K',ku==kt,'first diff',i, U[0][max(0,(i or 0)-2):(i or 0)+3], T[0][max(0,(i or 0)-2):(i or 0)+3])
print('drops U,T',nd); print('steps',sys.argv[1],'mismatches',bad,'sweeps U',su,'T',st)
