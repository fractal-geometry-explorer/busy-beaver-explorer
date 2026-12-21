import sys, pickle, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlayer import fmt, END, regular
seen = pickle.load(open('seen300k.pkl','rb'))
k=int(sys.argv[1]); K=int(sys.argv[2])
def ab(x):
    m,s=x
    if m>K: m=('O' if m%2 else 'E')+str(m%4)
    return (m,s)
byd=collections.defaultdict(set)
for t,d in seen.items():
    byd[d].add(tuple(ab(x) for x in t[-k:]))
acc=set()
for d in sorted(byd):
    acc|=byd[d]; print(d,len(acc),end='; ')
print()
c=collections.Counter(tuple(ab(x) for x in t[-k:]) for t in seen)
for z,v in sorted(c.items(),key=lambda x:-x[1]): print(fmt(tuple((m if isinstance(m,int) else 99,s) for m,s in z)).replace('99',''), [str(m) for m,s in z], v)
