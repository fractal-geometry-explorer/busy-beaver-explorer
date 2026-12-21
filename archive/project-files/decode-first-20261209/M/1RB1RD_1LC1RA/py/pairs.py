M="1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB"
T={}
for i,q in enumerate("ABCDEF"):
  for b in (0,1):
    t=M[7*i+3*b:7*i+3*b+3]
    T[(q,b)]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,t[2])
names={(0,1):'a',(1,1):'b',(0,0):'z',(1,0):'c'}
for cells in [(0,1),(1,1),(1,0),(0,0)]:
  for q in "ABCDEF":
    for side in ('L','R'):
      tp=list(cells); h=0 if side=='L' else 1; s=q; n=0
      while 0<=h<=1:
        tr=T[(s,tp[h])]
        if tr is None: s='HALT';break
        tp[h]=tr[0]; h+=tr[1]; s=tr[2]; n+=1
        if n>50: s='LOOP';break
      out='<' if h<0 else '>'
      print(f"{names[cells]} enter {q} from {side}: {names[tuple(tp)]} exit {out} {s} ({n})")
