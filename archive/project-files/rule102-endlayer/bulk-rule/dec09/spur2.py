import pickle,sys,os,collections
os.environ.setdefault('KE','4')
ARG=sys.argv[1:]; sys.argv=['x','0']
from sea3 import Sea, fmt, S, EX
from absint import END
sea=Sea(0)
def cl(m):
    return m if m<=EX else 'B%d'%(m%4)
def absw(t):
    return sea.norm(tuple((cl(m),s) for m,s in t))
R=pickle.load(open(ARG[0],'rb'))
seen=pickle.load(open('/home/user/w/seen3_1M.pkl','rb'))
real={}
for t,d in seen.items():
    a=absw(t)
    if a not in real or real[a]>d: real[a]=d
print('real abstract words',len(real),' abstract reach',len(R))
def depth(w):
    d=0
    while R[w] is not None: w=R[w]; d+=1
    return d
sp=[w for w in R if w not in real]
print('not seen among real:',len(sp), collections.Counter(depth(w) for w in sp))
sp.sort(key=depth)
F=lambda u:' '.join(map(fmt,u))
for w in sp[:int(ARG[1]) if len(ARG)>1 else 8]:
    p=R[w]; print(depth(w), F(p) if p else '', ' -> ', F(w))
