import sys; sys.path.insert(0,'.')
from ev import *
def S(n): return sum(4**j for j in range(2,n+1))
def summ(lg):
    out=[];cur=None
    for kind,b,a,info in lg:
        if kind=='tail':
            n,y=a; out.append('T(%d,y=%s)'%(n, y if y<10**6 else 'E-S=%d'%y if False else ('%.3g'%y)))
        elif kind=='odd': out.append('x[y%d->%d]'%(b[1],a[1]) if b[1]<10**6 else 'x')
        elif kind=='over':
            J=info[1]; n=b[0]
            if out and out[-1].startswith('o%d:'%n): out[-1]+=','+(str(J) if J<10**4 or 4**n-J<10**4 and False else ('4^n-%d'%(4**n-J) if 4**n-J<10**6 else ('%d'%J if J<10**6 else '*')))
            else: out.append('o%d:'%n+(str(J) if J<10**6 else ('4^n-%d'%(4**n-J) if 4**n-J<10**6 else '*')))
        elif kind=='END': out.append('E(%d,%s)'%(a[0],'%.3g'%a[1]))
    return ' '.join(out)
if __name__=='__main__':
    K=int(sys.argv[1]); W=W1()
    for k in range(1,K+1):
        lg=derive_log(W)
        if k%2==0 and k>=int(sys.argv[2]): print(k,summ(lg))
        W,_=predict(W)
