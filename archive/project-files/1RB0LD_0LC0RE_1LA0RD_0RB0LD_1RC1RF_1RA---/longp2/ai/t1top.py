import sys
exec(open('/tmp/w/fam/randfam.py').read().split("random.seed")[0])
for front in (['110'],['1010','110'],['110','1010'],['110','110'],['1000','110']):
  for k in (2,3,5):
    words=['10']+['1010']*k+front
    cells=''.join(words); n=len(cells)
    tape={i-n:int(ch) for i,ch in enumerate(cells) if ch=='1'}; pos0=-1
    cnt=0
    for it in range(200000):
        snap=dict(tape); ex,ok=plus_q0(tape,pos0); cnt+=1
        if not ok: break
    lo=min(min(snap),min(tape))
    pre=''.join(str(snap.get(i,0)) for i in range(lo,0)); post=''.join(str(tape.get(i,0)) for i in range(lo,0))
    rd=tparse(post.lstrip('0'))
    print(front,k,'+1s',cnt,ex,'\n   pre ',pre,'\n   post',post,[(PN[ROWS[r[-1]][1]],' '.join(r)) for r in rd])
