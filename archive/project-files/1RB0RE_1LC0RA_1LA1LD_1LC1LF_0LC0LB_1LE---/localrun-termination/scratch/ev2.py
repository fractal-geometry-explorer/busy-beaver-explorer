import sys, re, random, itertools
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py')
from phases import T, tail_cells
def blocks_of(cells):
    # cells start at head; leading ones count, then blocks after each 0
    i=0; lead=0
    while i<len(cells) and cells[i]==1: lead+=1; i+=1
    bl=[]
    while i<len(cells):
        if cells[i]==0: bl.append(0)
        else: bl[-1]+=1
        i+=1
    while bl and bl[-1]==0: bl.pop()
    return lead,bl
def comp(bl):
    out=[];i=0
    while i<len(bl):
        if bl[i]==1:
            j=i
            while j<len(bl) and bl[j]==1: j+=1
            out.append('1x%d'%(j-i) if j-i>1 else '1'); i=j
        else: out.append(str(bl[i])); i+=1
    return ' '.join(out)
def events(tl,W=4,maxs=10**6):
    cells=[0,1]*W+[1,1]+tail_cells(tl)+[0]*60
    s0=2*W+2; starts=[2*i for i in range(W)]+[2*W]; p=s0
    for b in tl: starts.append(p-1); p+=1+b
    pos=2*W; st=1; front=None; mx=pos; out=[]; n=0
    while n<maxs:
        a=cells[pos]
        if st==5 and a==1: out.append(('HALT',)); return out
        t=T[(st,a)]; cells[pos]=t[0]; pos+=t[1]; st=t[2]; n+=1; mx=max(mx,pos)
        if front is None and mx-pos>=4: front=pos+1
        if front is not None and pos<front:
            front=pos
            if pos+1 in starts:
                i=starts.index(pos+1)
                out.append((i,'ABCDEF'[st])+blocks_of(cells[pos:]))
        if pos<0: out.append(('exit','ABCDEF'[st])); return out
    return out
if __name__=='__main__':
    tl=eval(sys.argv[1])
    for e in events(tl):
        if len(e)==4: print(e[0],e[1],e[2],'|',comp(e[3]))
        else: print(e)
