import sys
src=open('/home/user/work/model/validate.py').read().split("from collections import Counter")[0]
src=src.replace("exec(open('model.py').read())","exec(open('/home/user/work/model/model.py').read())").replace("rng=random.Random(int(sys.argv[1])); N=int(sys.argv[2])","")
src=src.replace("[1]*12","[1]*WALL"); WALL=300; exec(src)
N_={(3,2):'m',(2,2):'0',(3,3):'1',(2,3):'2',(3,4):'3'}
f=lambda x:N_.get(x,'<%d%d>'%x)
def sh(ws,d0): return ''.join(f(x) for x in ws)+'|'+f(d0)
