import sys, re
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
def rle(s):
    out=[]; 
    for m in re.finditer(r'(1+|0+)',s): out.append(m.group(0)[0]+('^%d'%len(m.group(0)) if len(m.group(0))>1 else ''))
    return ' '.join(out)
def events(tl,W=4,maxs=10**6):
    cells=[0,1]*W+[1,1]+tail_cells(tl)+[0]*60
    # token starts in shifted coordinates: original block separators at s -> s-1
    s0=2*W+2; starts=[]; p=s0
    for b in tl: starts.append(p-1); p+=1+b
    end=p
    pos=2*W; st=1; front=None; mx=pos; out=[]; n=0
    while n<maxs:
        a=cells[pos]
        if st==5 and a==1: out.append(('HALT',n)); return out
        t=T[(st,a)]; cells[pos]=t[0]; pos+=t[1]; st=t[2]; n+=1; mx=max(mx,pos)
        if front is None and mx-pos>=4: front=pos+1
        if front is not None and pos<front:
            front=pos
            if pos in starts or pos+1 in starts:
                i=starts.index(pos) if pos in starts else starts.index(pos+1)
                R=''.join(map(str,cells[pos:])).rstrip('0')
                out.append((n,'tok%d'%i,'@' if pos in starts else '@+1','ABCDEF'[st],rle(R)))
        if pos<0: out.append(('exit','ABCDEF'[st],n)); return out
    return out
if __name__=='__main__':
    for e in events(eval(sys.argv[1])): print(e)
