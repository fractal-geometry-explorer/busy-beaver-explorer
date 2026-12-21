import sys
sys.path.insert(0,'/root/w')
from tr1 import run, tl_bits, W, V
q=int(sys.argv[1]); X=int(sys.argv[2]); N=int(sys.argv[3])
pre='010'+'1111'+'11100'+V*q+W*2+'11'+W*4+'11'+V*(X+2)
run(pre+tl_bits(), len(pre), N)
