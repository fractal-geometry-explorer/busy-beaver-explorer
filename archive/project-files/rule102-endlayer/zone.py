import sys, pickle, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlayer import fmt, END, regular
seen = pickle.load(open(sys.argv[1] if len(sys.argv)>1 else 'seen300k.pkl','rb'))
COMMON={(3,0),(3,2)}
def rare(x): return not (x[1]==3 or x in COMMON or x[1]==END)
def ab(x):
    m,s=x
    if s==3: return ('o1' if m==1 else 'o') if m%2 else 'e'
    return f'{m}_{s}' if s!=END else f'{m}$'
c=collections.Counter(); ex={}
pre=collections.Counter()
for t in seen:
    i=next((i for i,x in enumerate(t) if rare(x)), None)
    if i is None: c['(none) '+' '.join(ab(x) for x in t[-2:])]+=1; continue
    k=' '.join(ab(x) for x in t[max(0,i-2):])
    c[k]+=1; ex.setdefault(k,fmt(t))
print(len(c))
for k,v in c.most_common(70): print(v,k,'   ',ex.get(k,'')[:90])
