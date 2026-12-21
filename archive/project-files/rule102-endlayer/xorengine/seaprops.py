from cl import *
import collections,sys
f,mi=(('seen3_1M.pkl',3) if sys.argv[1]=='3' else ('seen1000000.pkl',0))
seen=pickle.load(open(f,'rb'))
def letters(sea): return [b for m,_ in sea for b in [1]+[0]*((m-1)//2)]
def props(sea):
    z=letters(sea)
    fuse=all(x[0]%4==3 for x in sea)
    pref= len(z)%2==0 and all(z[i]==z[i+1] for i in range(0,len(z),2))
    return ('F' if fuse else '-')+('P' if pref else '-')+('1' if sea and sea[-1][0]==1 else '-')+str(len(sea)%2)+('E' if not sea else '')
c=collections.Counter()
for t in seen:
    n=len(t); prev=-1
    for i,x in enumerate(t[:-1]):
        if not regular(x):
            if n-i>4 and prev>=0:   # mid, with a particle before
                c[(C(t[prev]), C(x), props(t[prev+1:i]))]+=1
            prev=i
for k,v in sorted(c.items()): print(v,k)
