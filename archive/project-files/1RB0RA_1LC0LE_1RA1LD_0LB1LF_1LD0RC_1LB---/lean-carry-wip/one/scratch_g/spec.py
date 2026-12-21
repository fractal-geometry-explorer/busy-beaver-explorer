import sys
sys.path.insert(0,'/root/w')
from sf import *
def W(e): return f"(110)^{e}" if not str(e).isdigit() else ' '.join(['1 1 0']*int(e))
def V(e): return f"(100)^{e}" if not str(e).isdigit() else ' '.join(['1 0 0']*int(e))
def S2(a,b,c,d,T='T'): return f"0^inf C> 0 1 0 1 1 1 1 {W(a)} 1 1 1 1 {W(b)} 1 0 0 1 0 0 {W(c)} 1 1 {V(d)} {T}"
def S1(a,b,c,d,T='T'): return f"0^inf C> 0 1 0 1 1 1 1 {W(a)} 1 1 1 1 {W(b)} 1 1 1 1 1 1 1 0 0 {W(c)} 1 1 {V(d)} {T}"
def Cp(n,w,R): return f"0^inf C> 0 1 0 {W(n)} 1 0 0 1 0 0 {W(w)} 1 0 0 1 0 0 {R}"
def Cq(n,w1,R): return f"0^inf C> 0 1 0 {W(n)} 1 0 0 1 0 0 {W(w1)} 1 0 1 1 1 1 {R}"
def enc(a,b,R): return f"{W(a)} 1 1 {V(b)} {R}"
def B(v,m,R): return f"1 0 1 1 {W(v)} 1 1 {V(m)} {R}"
def lv(x,y,R): return f"{W(x)} 1 1 1 0 0 {V(y)} {R}"
def cfg0(T): return f"0^inf C> 0 1 0 1 1 1 1 {T}"
def twin(X,T): return f"{W(2)} 1 1 1 1 0 {W(3)} 1 1 {V(X)} {T}"
Lx="0^inf 1 0 (010)^n 0 1 0 0 0 1 0 0 1 0 1 (001)^w+1 0 0 0 1 0 0 1 0"
