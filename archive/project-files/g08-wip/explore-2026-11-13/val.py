import sys, re
sys.argv=[sys.argv[0]]
import hacc
M="1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD"
direct={}
for line in open('/tmp/claude-0/h100726/ph4e11.txt'):
    a=line.split(' F> ')
    if len(a)==2: direct[int(a[0])]=a[1].strip()
print(len(direct),'direct phase starts')
def expand(run):
    return "".join("".join(map(str,x))*c for x,c in reversed(run.right[1:]))
def unrle(s):
    return re.sub(r" \((\d{4})\)\^(\d+) ", lambda g: g.group(1)*int(g.group(2)), s)
hit=[0]
def cb(h,j):
    if j is None and h.run.steps in direct:
        got=expand(h.run).rstrip('0'); want=unrle(direct[h.run.steps]).lstrip('0').rstrip('0')
        ok = got.lstrip('0')==want
        hit[0]+=1; print(h.run.steps, 'OK' if ok else 'MISMATCH')
h=hacc.H(M,4); h.go(2.5e10,cb)
print('hits',hit[0],'final steps',h.run.steps)
