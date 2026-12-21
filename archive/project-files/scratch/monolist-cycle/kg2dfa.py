import sys
# build DFA from k-window list; direction: 'L' windows read left->right (far->head) ; 'R' for right side read far-right->head => reverse windows
W=[l.strip() for l in open(sys.argv[1]) if l.strip()]; side=sys.argv[2]
if side=='R': W=[w[::-1] for w in W]
k=len(W[0]); S=set(W)
start='0'*(k-1)
ids={start:0}; order=[start]; trans=[]
i=0
while i<len(order):
    s=order[i]; row=[]
    for b in '01':
        if s+b in S:
            t=(s+b)[1:]
            if t not in ids: ids[t]=len(order); order.append(t)
            row.append(ids[t])
        else: row.append(-1)
    trans.append(row); i+=1
print(len(order),0)
for r in trans: print(r[0],r[1])
