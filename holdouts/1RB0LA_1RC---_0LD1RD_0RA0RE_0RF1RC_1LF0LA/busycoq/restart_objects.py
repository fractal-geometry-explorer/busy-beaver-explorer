# Decode the RESTART lines of epochsim (run with flags "rx") into objects: M<g> = marker 0^g 1^6, J = 1^12 0^2 1^4,
# E[g=..,K=..] = gap g then the remains 1^7 (0 1^6)^K ... of a main counter. usage: restart_objects.py LOG
import sys,re,math
def toks(line):
    parts=line.split('R:')[1].split()
    runs=[]
    for p in parts:
        if p.startswith('...'): break
        if '^' not in p: continue
        a,b=p.split('^'); runs.append((int(a),int(b)))
    return runs
def fmt(x): return str(x) if x<10**7 else f'2^{math.log2(x):.3f}'
def objs(runs):
    out=[];i=0
    while i<len(runs):
        a,b=runs[i]
        if a==0 and i+1<len(runs) and runs[i+1]==(1,6) and b>2:
            out.append(f'M{fmt(b)}'); i+=2; continue
        if runs[i:i+3]==[(1,12),(0,2),(1,4)]:
            out.append('J'); i+=3; continue
        if a==0 and i+1<len(runs) and runs[i+1]==(1,7):
            # main remains
            k=0;j=i+2
            while j+1<len(runs) and runs[j]==(0,1) and runs[j+1]==(1,6): k+=1; j+=2
            out.append(f'E[g={fmt(b)},K={k}]'+' '.join(f'{x}^{y}' for x,y in runs[j:j+8])); i=len(runs); continue
        out.append(f'{a}^{fmt(b)}'); i+=1
    return out
for line in open(sys.argv[1]):
    if line.startswith('RESTART'):
        f=line.split()
        print(f[1], ' '.join(objs(toks(line))))
