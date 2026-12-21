import sys
sys.path.insert(0,'.')
from qweight import *
u=sys.argv[1]
for r in range(int(sys.argv[2])):
    new,G,d=round_data(u); wq,wk,p=weights(u)
    print(r,"a",lead(u),"WQ %.4f WK %.4f P %.4f  delta_end %.4f"%(float(wq),float(wk),float(p),float(d)), pad(u)[-50:])
    u=new
