import sys, json
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from absint2 import absint2
from rsys import load
S=load(sys.argv[1]); T,m,k=map(int,sys.argv[2:5])
r=absint2(S,T=T,m=m,k=k,max_states=int(sys.argv[5]) if len(sys.argv)>5 else 300000)
r.pop('set',None); r['pairs']=[len(p) for p in r.get('pairs',[])]
print(sys.argv[1:5], json.dumps(r)[:900])
