import pickle,sys,os,collections
os.environ.setdefault('KE','4'); os.environ.setdefault('EX','8')
sys.argv=['x','0']
from sea3 import Sea, EX
sea=Sea(0)
def cl(m): return m if m<=EX else 'B%d'%(m%4)
seen=pickle.load(open('/home/user/w/seen3_1M.pkl','rb'))
byd=collections.defaultdict(list)
for t,d in seen.items(): byd[d].append(t)
S=set(); P=collections.Counter()
for d in sorted(byd):
    new=0
    for t in byd[d]:
        a=sea.norm(tuple((cl(m),s) for m,s in t))
        if a not in S: S.add(a); new+=1
    np=max(sum(1 for x in t[:-1] if not (x[1]==3 and x[0]%2)) for t in byd[d])
    print(d,len(byd[d]),'new',new,'total',len(S),'max particles',np)
