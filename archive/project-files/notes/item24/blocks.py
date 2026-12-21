# macro behaviour of each state on 2-cell blocks
from sim import tm
for s in 'ABCDEF':
  for d in (1,-1):  # entering moving right (from left) at left cell, or moving left at right cell
    for blk in ('10','01','11','00'):
        tape=[int(c) for c in blk]; p=0 if d==1 else 1; st=s; n=0
        while 0<=p<2 and n<50:
            tr=tm[(st,tape[p])]
            if tr is None: st='H';break
            w,dd,ns=tr;tape[p]=w;p+=dd;st=ns;n+=1
        print(s,'R' if d==1 else 'L',blk,'->',''.join(map(str,tape)),st,'exit', 'R' if p==2 else ('L' if p==-1 else '?'),n)
