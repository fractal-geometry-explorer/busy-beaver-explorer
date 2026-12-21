from ws import *
import random
def predict_types(X):
    """X: old word after phase 1 (X[0] is the dropped i). returns predicted D-pattern of new word."""
    m=0; out=[]
    for t in X:
        if t=='D': out.append('D'); m=2*m+1
        else:
            b=1 if t=='i' else 0
            out.append('d' if (b+m)%2==1 else 'D'); m=(b+m)//2
    return out, m
def isD(t): return 'D' if t=='D' else 'd'
def check(w):
    X=list(w); c=pure_carry(X,0,2047)
    if c: X.extend(incNil(c))
    p,m=predict_types(X)
    try: out,fl=epoch(w)
    except NoFlush: return None
    a=''.join(isD(t) for t in out)
    return a, ''.join(p), m, fl
if __name__=='__main__':
    from conv1 import rnd_frac
    random.seed(7); bad=0
    for it in range(300):
        f=rnd_frac(random.randint(5,120), lo=random.choice([-3,-10,-40]))
        I=random.choice([I0,I1]) if it%2 else [random.choice('oi') for _ in range(17)]
        r=check(Pre+f+I)
        if r is None: print('noflush'); continue
        a,p,m,fl=r
        if not a.startswith(p): bad+=1; print('MISMATCH',len(a),len(p)); print(a); print(p)
    print('bad',bad)
