import subprocess,sys
M='1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE'
def D(i): return 3 if i==0 else 2*4**i
def R(words, maxsteps=10**11):
    bl=[3*w+1 for w in words]
    out=subprocess.run(['./rmap2']+[str(b) for b in bl],capture_output=True,text=True,env={'MAXSTEPS':str(maxsteps)}).stdout
    if ':' not in out: return out.strip(),None
    a,b=out.split(':'); toks=b.split()
    res=[]
    for t in toks:
        if t.startswith('0^'): res.append('Z'+t[2:]); continue
        x=int(t); res.append((x-1)//3 if (x-1)%3==0 else 'b%d'%x)
    return int(a),res
def gen(words):
    m=len(words); return [2*4**m+1]+[words[j]-D(m-1-j) for j in range(m)]
