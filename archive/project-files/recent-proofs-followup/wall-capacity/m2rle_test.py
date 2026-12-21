import sys,subprocess; sys.path.insert(0,'/tmp/wc'); from m2rle import *
p=subprocess.Popen(['/tmp/wc/phase'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
import random; random.seed(5)
def tostr(L):
    s=''.join(str(a)*n for a,n in L); return s.lstrip('0')
for P,z in [('1'*14,11),('111111000000000011111111111100000000111111000011111111111111111111',283),('1111110000000000111111111111000000001111110000111111',281)]:
    L=from_str(P,z)
    # first step must move off start; run with stop after >0 macros
    r=run(L,[],'B',0,stop=None,maxmacro=3)
    r=run(r[1],r[3],r[4],r[2],stop=phase_stop)
    Lr=r[1]; zz=Lr[-1][1]; Pn=tostr(Lr[:-1])
    p.stdin.write(f"{P} {z}\n"); p.stdin.flush(); ref=p.stdout.readline().split()
    print(r[0], Pn==ref[0], zz, ref[1], r[5]+3, ref[3])
