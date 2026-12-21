"""Run-length version of reset_model.py: same rule, digits stored as (value, count) runs."""
import sys
sys.setrecursionlimit(10000)

class Odd(Exception): pass

def reset_runs(mid):
    """mid: runs [(d,k)] strictly between the leading 1 and the trigger 1 (spatial order)."""
    runs=[list(r) for r in mid]
    dlast=runs[-1][0]; runs[-1][1]-=1
    if runs[-1][1]==0: runs.pop()
    stack=[['Z']]+[['D',d,k] for d,k in runs]
    C=2*dlast-1; phases=0; events=[]
    while True:
        phases+=1
        R=C+1; p=-1; out=[]
        def emit(v,k):
            if k<=0: return
            if out and out[-1][0]==v: out[-1][1]+=k
            else: out.append([v,k])
        while stack and R>0:
            top=stack[-1]; t=top[0]
            if t=='X':
                m=min(top[1],R); p+=3*m; R-=m; top[1]-=m
                if top[1]==0: stack.pop()
            elif t=='Z':
                R-=1; emit(p+5,1); p=-1; stack.pop()
            elif t=='D':
                d,k=top[1],top[2]
                f=0 if p!=-1 else min(k,R//(d-1))
                if f>0:
                    emit(3*d-2,f); R-=f*(d-1); top[2]-=f
                    if top[2]==0: stack.pop()
                else:  # split one copy into z + x^(d-2)
                    top[2]-=1
                    if top[2]==0: stack.pop()
                    stack.append(['Z'])
                    if d>2: stack.append(['X',d-2])
            elif t=='P':
                R-=1; stack.pop(); r=0
                while stack and stack[-1][0] in ('X','D'):
                    if stack[-1][0]=='X': r+=stack.pop()[1]
                    else:
                        events.append(('P-into-D',stack[-1][1])); d=stack[-1][1]
                        if d==2: break
                        stack[-1][2]-=1
                        if stack[-1][2]==0: stack.pop()
                        stack.append(['Z']); stack.append(['X',d-2])
                if stack and stack[-1][0]=='Z': stack.pop()
                elif stack and stack[-1][0]=='P':
                    # P meets an older park: the reset ends (checked on small cases against direct runs)
                    events.append(('P-on-P',))
                    stack.pop(); r2=0
                    while stack and stack[-1][0]=='X': r2+=stack.pop()[1]
                    if not stack or stack[-1][0]!='Z': raise Odd(('no z under P-on-P',stack))
                    stack.pop()
                    digs=[]
                    for it in stack:
                        if it[0]=='Z': digs.append([2,1])
                        elif it[0]=='X':
                            if not digs or digs[-1][1]!=1: raise Odd(('X after run',stack))
                            digs[-1][0]+=it[1]
                        elif it[0]=='D': digs.append([it[1],it[2]])
                        else: raise Odd(('marker under P-on-P',stack))
                    if not digs or digs[0][0]!=2: raise Odd(('no leading z under P-on-P',stack))
                    pass   # the leading z reads as 1 2
                    digs.append([p+r+r2+4,1])
                    res=[[1,1]]
                    seq=[d for d in digs if d[1]>0]+[list(o) for o in reversed(out)]+[[R+1,1]]
                    for v,k in seq:
                        if res[-1][0]==v: res[-1][1]+=k
                        else: res.append([v,k])
                    return res,phases,events
                else: events.append(('P-no-z',stack[-1][0] if stack else None))
                p+=r+5
            elif t=='Pm':
                R-=1; p+=4; stack.pop()
        if not stack and R>0:
            res=[[1,1]]
            for v,k in reversed(out):
                if res[-1][0]==v: res[-1][1]+=k
                else: res.append([v,k])
            last=max(R-1,0)+1
            if res[-1][0]==last: res[-1][1]+=1
            else: res.append([last,1])
            return res,phases,events
        if not stack: events.append(('free-empty',))
        if not out: raise Odd(('no output in phase',phases,p,stack[-3:]))
        D=out[0][0]; out[0][1]-=1
        if out[0][1]==0: out.pop(0)
        C=2*D-1
        if p>=0:
            stack.append(['P'])
            if p>0: stack.append(['X',p])
        else:
            stack.append(['Pm']); events.append(('Pm-rest' if out else 'Pm-norest',phases))
        first=True
        for v,k in reversed(out):
            if first and p<0:
                if v>2: stack.append(['X',v-2])
                k-=1
            first=False
            if k>0: stack.append(['D',v,k])

def show(runs):
    return ' '.join(f"{d}" if k==1 else f"{d}^{k}" for d,k in runs)

def parse(s):
    r=[]
    for w in s.split():
        d,_,k=w.partition('^'); r.append([int(d),int(k or 1)])
    return r

def simple(runs):
    """apply simple phases until last digit is 1; returns new runs and number of phases"""
    c=runs[-1][0]; n=c-1
    new=[[1,1]]
    if n>0: new.append([2,n])
    for d,k in runs[1:-1]:
        if new[-1][0]==d: new[-1][1]+=k
        else: new.append([d,k])
    new.append([1,1]); return new,n

if __name__=='__main__':
    import importlib.util
    spec=importlib.util.spec_from_file_location('m','/tmp/g140/model.py'); m=importlib.util.module_from_spec(spec)
    import io,contextlib
    with contextlib.redirect_stdout(io.StringIO()): spec.loader.exec_module(m)
    for a,b in m.DATA:
        r,ph,ev=reset_runs(parse(a)[1:-1])
        print('OK' if show(r)==b else 'BAD', ph, show(r)[:100])
