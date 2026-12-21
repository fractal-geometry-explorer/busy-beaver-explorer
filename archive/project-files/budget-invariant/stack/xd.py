# segment transducer table for H47099 table: enter word w from right side moving left in state q (head on last cell),
# or from left side moving right (head on first cell). Report exit side, state, written word (or loops/halts/stays).
M="1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---"
T={}
for i,g in enumerate(M.split('_')):
    for r in (0,1):
        t=g[3*r:3*r+3]; T[('ABCDEF'[i],r)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,t[2])
def cross(w,q,side):
    tape=list(w); h=len(w)-1 if side=='R' else 0; seen=set(); st=0
    while 0<=h<len(w):
        key=(h,q,tuple(tape))
        if key in seen: return 'LOOP'
        seen.add(key)
        t=T[(q,tape[h])]
        if t is None: return 'HALT'
        tape[h]=t[0]; h+=t[1]; q=t[2]; st+=1
    return ('exitL' if h<0 else 'exitR', q, ''.join(map(str,tape)), st)
for w in ['01','10','1','0','11','00','0101','011','110']:
    for side,qs in (('R','ABCDEF'),('L','ABCDEF')):
        row=[]
        for q in qs:
            r=cross([int(c) for c in w],q,side)
            row.append(f"{q}:{r if isinstance(r,str) else r[0][4]+r[1]+' '+r[2]}")
        print(f"{w:5s} enter-{side}: "+'  '.join(row))
