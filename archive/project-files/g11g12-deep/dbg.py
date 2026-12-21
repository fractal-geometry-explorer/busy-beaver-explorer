import sys; sys.path.insert(0,'.')
from chain import *
e=Engine(sys.argv[1],int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]))
print(e.run(int(float(sys.argv[2]))), e.t, e.chunks, e.fails, e.direct)
for k,v in e.why.most_common(12): print(v,k)
