"""Compute the table of lean/Inside.lean: which (left kind, state) can follow when the head has read a cell and leaves it to the right.

usage: python3 regular/inside.py        Left kinds: 0, 1 = after a pair 10, 11; 2, 3 = after the first 1 of a pair (last pair 10, 11).
Entry 6 * kind + state, bit 24 = halt.  far.cpp does the same for any automaton.  Lean checks the table; nothing here is trusted.
"""
T=["1RB1LA","1RC1RE","1RD0RD","1LA1RC","1RF0LE","1RA---"]
# left states: 0,1 = after the pair 10, 11; 2,3 = after the first 1 of a pair, last whole pair 10, 11
D=[(None,2),(None,3),(0,1),(0,1)]; H=24
M=[[0]*25,[0]*25]; M[0][H]=M[1][H]=1<<H; L=[]
for q in range(6):
    for r in (0,1):
        x=T[q][3*r:3*r+3]
        for i in range(4):
            if x=='---': M[r][6*i+q]|=1<<H
            elif x[1]=='R':
                j=D[i][int(x[0])]; M[r][6*i+q]|=1<<(H if j is None else 6*j+ord(x[2])-65)
        if x[1]=='L': L.append((q,r,int(x[0]),ord(x[2])-65))
ch=True
while ch:
    ch=False
    for q,r,w,t in L:
        for i in range(4):
            for b in (0,1):
                j=D[i][b]
                if j is None: continue
                for s in range(25):
                    if M[b][6*i+t]>>s&1:
                        n=M[r][6*j+q]|M[w][s]
                        if n!=M[r][6*j+q]: M[r][6*j+q]=n; ch=True
print(M[0]);print(M[1])
for s in range(24):
    v={s};st=[s]
    while st:
        u=st.pop()
        for x in range(25):
            if M[0][u]>>x&1 and x not in v: v.add(x);st.append(x)
    assert H not in v
print("blank tape on the right: no halt from any of the 24 pairs")
