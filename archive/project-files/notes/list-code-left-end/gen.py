from sim import parse
import sys
T=parse('1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC')
def rt(blocks,t,gap=60,maxs=10**6):
    cells=[]
    for b in blocks: cells+=[1]*b+[0]
    cells+=[1]*t
    tape={i:c for i,c in enumerate(cells)}; p=len(cells); start=p; st='D'; n=0
    while True:
        r=tape.get(p,0); tr=T[(st,r)]
        if tr is None: return 'HALT',n
        w,d,st=tr; tape[p]=w; p+=d; n+=1
        if p<0: return 'LEFT'
        if st=='D' and p>start and all(tape.get(q,0)==0 for q in range(p,p+gap)) and n>1: break
        if n>maxs: return 'LONG'
    s=''.join(str(tape.get(i,0)) for i in range(0,p))
    parts=s.split('0')
    return [len(x) for x in parts[:-1]], len(parts[-1]), p-start, n
G=[20,20]
for t in range(1,10):
    for last in [2,3,4,5,6,7]:
        print(t,last,rt(G+[5,2,last],t))
