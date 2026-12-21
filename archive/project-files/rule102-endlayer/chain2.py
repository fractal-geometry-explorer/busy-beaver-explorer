import sys, pickle, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlayer import fmt, END, regular
seen = pickle.load(open('seen300k.pkl','rb'))
c=collections.Counter(); mind=collections.Counter()
for t in seen:
    n=len(t)
    for i,x in enumerate(t):
        if x[1]==3 and x[0]%2==0:
            j=i+1
            while j<n and regular(t[j]) and t[j][0]%4==3: j+=1
            if j+1<n and t[j]==(1,3) and t[j+1]==(1,0): c['e then 3s then 1 1_0', x[0]%4]+=1
            if j<n and t[j]==(1,0): c['e then 3s then 1_0']+=1
    # distance from any even to the next 1_0, counting tokens
    if (1,0) in t:
        k=t.index((1,0))
        evs=[i for i,x in enumerate(t[:k]) if x[1]==3 and x[0]%2==0]
        if evs: mind[k-max(evs)]+=1
        else: mind['none']+=1
print(c); print('gap from last even before 1_0 to it:', sorted(mind.items(),key=str))
