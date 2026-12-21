import sys
sys.path.insert(0,'/tmp/w/ctl')
DEAD=-1
def locD(fs,F):
    m=(1<<(F-1))-1; idx={0:0}; d=[]; todo=[0]
    while todo:
        q=todo.pop(0); row=[]
        for x in (0,1):
            v=(q<<1)|x
            if v not in fs: row.append(DEAD); continue
            n=v&m
            if n not in idx: idx[n]=len(idx); todo.append(n)
            row.append(idx[n])
        d.append(row)
    return d
def wr(d,fn):
    with open(fn,'w') as f:
        f.write('%d\n'%len(d))
        for a,b in d: f.write('%d %d\n'%(a,b))
fn,F=sys.argv[1],int(sys.argv[2])
S={'L':set(),'R':set()}
for line in open(fn):
    a,v=line.split(); S[a].add(int(v))
wr(locD(S['L'],F),'L%d.dfa'%F); wr(locD(S['R'],F),'R%d.dfa'%F)
wr([[0,1],[2,1],[DEAD,1]],'SL.dfa'); wr([[0,1],[2,1],[3,1],[DEAD,1]],'SR.dfa')
