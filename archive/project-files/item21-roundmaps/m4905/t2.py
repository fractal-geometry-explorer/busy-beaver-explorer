import sys, collections
import model, check
N=int(sys.argv[1]); s=('A',(7,)); labs=collections.Counter(); bad=0
for r in range(N):
    while True:
        s2,lab=model.step(s)
        res=check.reach(s,s2, maxn=10**8)
        if res[0] not in ('ok','halt'): print('FAIL',r,lab,s,s2,res); bad+=1
        labs[lab]+=1
        s=s2
        if s is None or s[0]=='A': break
print('rounds',N,'bad',bad,'last',s[1][:3], max(s[1]))
print(labs)
