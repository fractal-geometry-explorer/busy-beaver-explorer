exec(open('/home/user/work/model/roundsim.py').read())
import sys
N={(3,2):'m',(2,2):'0',(3,3):'1',(2,3):'2',(3,4):'3'}
f=lambda x:N.get(x,'<%d%d>'%x)
ws=[(3,3),(3,3)]; d0=(3,3)
toks=[('Z',6),('M',),('Z',6),('T',),('Z',int(sys.argv[1])),('M',),('Z',int(sys.argv[2]))]
log=[]
try: r=climb(ws,d0,toks,maxev=10**7,log=log)
except Exception as e: print('FLAG',str(e)[:200])
seen=set()
for x in log:
    w=''.join(f(y) for y in x[1])+'|'+f(x[2])
    print(x[0],w)
