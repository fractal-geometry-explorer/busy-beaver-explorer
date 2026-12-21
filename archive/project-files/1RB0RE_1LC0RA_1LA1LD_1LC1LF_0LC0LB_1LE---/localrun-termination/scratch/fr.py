import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
def run(tl,W=4,show=True):
    cells=[0,1]*W+[1,1]+tail_cells(tl)+[0]*40
    s0=2*W+2
    bounds=[];p=s0
    for b in tl: bounds.append(p); p+=1+b
    idx=0
    while idx<len(tl) and tl[idx] in (1,2): idx+=1
    sep=bounds[idx] if idx<len(tl) else p
    pos=2*W; st=1; front=None; mx=0; n=0; ev=[]
    while True:
        a=cells[pos]
        if st==5 and a==1: ev.append(('HALT',n)); break
        if front is None and pos>=sep: front=sep
        if front is not None and pos<front:
            front=pos
            ev.append((n,pos,'ABCDEF'[st],mx-sep,''.join(map(str,cells[pos:sep+12]))))
            mx=pos
        t=T[(st,a)]; cells[pos]=t[0]; pos+=t[1]; st=t[2]; n+=1; mx=max(mx,pos)
        if pos<0: ev.append(('exit','ABCDEF'[st],n)); break
    return ev,sep
if __name__=="__main__":
  ev,sep=run(eval(sys.argv[1]))
  for e in ev: print(e)
