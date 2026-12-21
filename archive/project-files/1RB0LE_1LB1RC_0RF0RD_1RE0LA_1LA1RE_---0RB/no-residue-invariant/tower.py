# For odd bottom u, z = u*2^a evaluates the tower w_j(u), j=0..a-1, independent of a.
# h(u) = first j with H(w_j) halting (z = u*2^a halts iff h(u) < a, unless a loop comes first).
import sys, threading
sys.setrecursionlimit(20000); threading.stack_size(1<<28)
class Halt(Exception): pass
class Loop(Exception): pass
class Fuel(Exception): pass
C=[0]
def H(z):
    C[0]+=1
    if C[0]>200000: raise Fuel
    if z&1: return 3*(z+1)>>1
    a=(z&-z).bit_length()-1; u=z>>a
    if u==1: raise Halt
    if u==5: raise Loop
    if u==3: v=14; j=2
    else: v=3*(u+1)>>1; j=1
    while j<=a:
        v=(u<<j)-4+H(v+1); j+=1
    return v
def tower(u, J):
    v = 14 if u==3 else 3*(u+1)>>1; j = 2 if u==3 else 1
    for jj in range(J):
        C[0]=0
        try: v=(u<<j)-4+H(v+1)
        except Halt: return ('H',j)
        except Loop: return ('L',j)
        except (Fuel,RecursionError): return ('?',j)
        j+=1
    return ('-',J)
def main():
    out=[]
    for u in range(3,4000,2):
        if u in (5,): continue
        r=tower(u,40)
        if r[0] in 'HL': out.append((u,)+r)
    print('odd bottoms u<4000 whose tower halts/loops within 40 levels (u, kind, needs a >= level):')
    print(out[:200]); print(len(out)); import pickle; pickle.dump(out,open("tower.pkl","wb"))
threading.Thread(target=main).start()
