import os; HERE = os.path.dirname(os.path.abspath(__file__))
import subprocess, sys, time
CS=[int(a) for a in sys.argv[1].split(',')]; N=int(sys.argv[2]); MAXF=int(sys.argv[3])
TAILS=['','1011','1000','10111000','1000100010111011','10011011','100010011011']
P=subprocess.Popen(['./epo'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
def ask(X,c,arr):
    P.stdin.write('%s %d %d %d %d\n'%(X or '-',c,arr,N,300)); P.stdin.flush()
    return P.stdout.readline().split()
def show(X): return ' '.join(X[i:i+4] for i in range(0,len(X),4)) or '(none)'
start='110001000101'
seen={start:None}; todo=[start]; bad=[]; zs={}
t0=time.time()
while todo and len(seen)<MAXF:
    F=todo.pop(0)
    for tail in TAILS:
        for c in CS:
            for arr in (0,1):
                r=ask(F+tail,c,arr)
                if r[0]!='OK': bad.append((show(F),show(tail),c,arr,' '.join(r))); continue
                z=int(r[1]); zs[z]=zs.get(z,0)+1
                for f in r[2:]:
                    f='' if f=='-' else f
                    if f not in seen: seen[f]=(F,c,arr); todo.append(f)
print('fronts',len(seen),'unexplored',len(todo),'bad',len(bad),'time %.0f'%(time.time()-t0))
print('zero words gained per epoch',sorted(zs.items()))
from collections import Counter
print('front sizes',sorted(Counter(len(f)//4 for f in seen).items()))
for f in list(seen)[:80]: print('  ',show(f))
print('BAD kinds',Counter(b[4] for b in bad))
for b in [b for b in bad if 'HALT' in b[4]][:25]: print('  ',b)
import pickle
pickle.dump(seen,open('seen.pkl','wb'))
