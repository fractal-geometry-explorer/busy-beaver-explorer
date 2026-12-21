import sys
T = {('A', 0): (1, 1, 'B'), ('A', 1): (1, -1, 'E'), ('B', 0): (1, 1, 'C'), ('B', 1): (1, -1, 'F'),
     ('C', 0): (0, 1, 'D'), ('C', 1): (1, 1, 'D'), ('D', 0): (1, -1, 'E'), ('D', 1): (0, 1, 'E'),
     ('E', 0): (0, -1, 'A'), ('E', 1): (0, -1, 'B'), ('F', 1): (1, -1, 'E')}
def fwd(x):
    s='0'+'0'.join('1'*r for r in x)
    tape={i:int(c) for i,c in enumerate(s)}; hi=len(s)-1
    h=0; st='E'; k=0
    while True:
        c=tape.get(h,0); w,d,ns=T[(st,c)]; tape[h]=w; h+=d; st=ns; k+=1
        if h>hi: # left the original tape on the right
            cells=''.join(str(tape.get(i,0)) for i in range(min(tape),max(tape)+1))
            return st, cells, k
for x in eval(sys.argv[1]):
    st,cells,k=fwd(x)
    print(x, st, cells.strip('0'), [len(b) for b in cells.strip('0').split('0')])
