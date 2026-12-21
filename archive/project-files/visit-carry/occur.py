"""For each machine with a pumping letter system, simulate from blank and measure how much of the tape on the visit
side parses as letters of the system (read inward from the head position where state F starts a visit)."""
import json, sys
from visit_screen import parse
def sim(tm, steps):
    T=parse(tm); tape=bytearray(1<<16); p=1<<15; s=0; lo=hi=p
    for t in range(steps):
        tr=T[(s,tape[p])]
        if tr is None: return None
        tape[p]=tr[0]; p+=tr[1]; s=tr[2]; lo=min(lo,p); hi=max(hi,p)
        if p<8 or p>len(tape)-8: return None
    return tape,lo,hi,p,s
def coverage(tm,F,B,side,l,letters,steps=3_000_000,samples=40):
    T=parse(tm); tape=bytearray(1<<17); p=1<<16; s=0; lo=hi=p; best=(0,0)
    inw = 1 if side=='R' else -1; Fi='ABCDEF'.index(F); every=steps//samples; res=[]
    for t in range(steps):
        tr=T[(s,tape[p])]
        if tr is None: return 'HALT',t
        tape[p]=tr[0]; p+=tr[1]; s=tr[2]
        if p<lo: lo=p
        if p>hi: hi=p
        if p<4 or p>len(tape)-4: break
        if t>=every*len(res)+every and s==Fi:
            # parse inward from p in letters of length l, count letters until mismatch or blank tail
            q=p; n=0; end = hi if inw==1 else lo
            while (q<=end if inw==1 else q>=end):
                w=''.join(str(tape[q+inw*i]) for i in range(l))
                if w not in letters: break
                n+=1; q+=inw*l
            total=abs(end-p)+1
            res.append((t,n*l,total))
    return res
if __name__=='__main__':
    for line in open('systems.jsonl'):
        r=json.loads(line)
        if not r['pumps']: continue
        letters=set(r['base'])|{x[0] for o in r['pumps'] for x in o}|{r['base'][c][0] for c in r['base']}
        res=coverage(r['tm'],r['F'],r['B'],r['side'],r['l'],letters)
        if isinstance(res,tuple): print(r['tm'],res); continue
        last=res[-8:]
        frac=sum(a for _,a,_ in last)/max(1,sum(b for _,_,b in last))
        print(r['tm'],r['F'],r['B'],r['side'],r['l'],'parsed fraction %.2f'%frac, last[-1])
