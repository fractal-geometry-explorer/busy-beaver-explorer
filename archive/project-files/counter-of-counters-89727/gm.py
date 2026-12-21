# group-level pass model for 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA
import re, subprocess, sys
M='1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA'
def cells_of(line):
    cells=[]
    for tok in line.split()[1:]:
        mm=re.fullmatch(r'(?:([A-F])>)?([01])(?:\^(\d+))?', tok)
        if mm.group(1): break
        cells.append(mm.group(2)*int(mm.group(3) or 1))
    return ''.join(cells)
def groups(cells):
    cells=cells.lstrip('0')
    if len(cells)%2: cells='0'+cells
    syms=[cells[i:i+2] for i in range(0,len(cells),2)]
    out=[];i=0
    while i<len(syms):
        p=q=0
        while i<len(syms) and syms[i]=='01': p+=1;i+=1
        while i<len(syms) and syms[i]=='11': q+=1;i+=1
        if p==q==0: return None  # '10' or '00' pair: not a group tape
        out.append((p,q))
    return out
def restored(P,Q):
    if Q%3==0: return [(2,P+1)]+[(2,1)]*(Q//3-1)
    if Q%3==2: return [(2,P)]+[(2,1)]*(Q//3)
    raise ValueError
def pass_model(gs):
    """gs: groups in reading order, last = end (P.0). Returns new list or (None, reason)."""
    end=gs[-1]; body=gs[:-1]
    if end==(1,0): newend=[(3,0)]
    elif end[1]==0 and end[0]>=2: newend=[(2,end[0]-1),(1,0)]
    else: return None,'end %s'%(end,)
    out=[]  # new groups right of the turn, reading order reversed accumulation
    i=len(body)-1
    while True:
        if i<0: return None,'carry off left'
        P,Q=body[i]
        if P==1:
            if i!=0: return None,'inner 1.q'
            if Q%3==1: return None,'overflow 1.%d'%Q
            new=[(1,3 if Q%3==2 else 4)]+[(2,1)]*((Q-2)//3)
            return new+out+newend,'left-end'
        if Q==0: return None,'Q=0 group'
        if Q%3!=1:
            out=restored(P,Q)+out; i-=1; continue
        # turn
        if Q>=4:
            new=[(P+1,3)]+[(2,1)]*((Q-1)//3-1)
            return body[:i]+new+out+newend, 'C-turn'
        # E-turn: merge with first restored group to the right
        if not out:
            if newend[0][0]!=2: return None,'E-turn at end 1.0'
            x=newend[0]; return body[:i]+[(P+1,x[1]+2)]+newend[1:],'E-turn-end'
        x=out[0]
        assert x[0]==2
        return body[:i]+[(P+1,x[1]+2)]+out[1:]+newend,'E-turn'
def fmt(gs):
    r=[];n=0
    for g in gs:
        if g==(2,2): n+=1; continue
        if n: r.append('W%d'%n); n=0
        r.append('%d.%d'%g)
    if n: r.append('W%d'%n)
    return ' '.join(r)
if __name__=='__main__':
    steps=sys.argv[1]
    p=subprocess.Popen(['/tmp/tmrun',M,steps,'at','B','R','1000000000'],stdout=subprocess.PIPE,text=True)
    prev=None; ok=0; bad=[]; reasons={}
    for line in p.stdout:
        if not line[:1].isdigit(): continue
        n=int(line.split()[0]); g=groups(cells_of(line))
        if prev is not None and prev[1] is not None:
            pred,why=pass_model(prev[1])
            if pred==g: ok+=1; reasons[why]=reasons.get(why,0)+1
            else: bad.append((prev[0],n,why,prev[1],g))
        prev=(n,g)
    print('ok',ok,reasons,'bad',len(bad))
    for s0,s1,why,a,b in bad[:60]:
        print(s0,s1,why,'\n   ',fmt(a)[:300],'\n   ',fmt(b)[:300] if b else b)
