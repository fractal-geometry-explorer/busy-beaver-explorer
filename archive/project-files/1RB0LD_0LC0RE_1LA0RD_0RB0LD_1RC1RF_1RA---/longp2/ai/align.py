import sys,random,collections
exec(open('/tmp/w/fam/randfam.py').read().split("random.seed")[0])
random.seed(int(sys.argv[1]))
for trial in range(int(sys.argv[2])):
    k=random.randint(2,5)
    words=['10']+['1010']*k+[random.choice(['1000','1010','110','110']) for _ in range(random.randint(2,7))]
    cells=''.join(words); n=len(cells)
    tape={i-n:int(ch) for i,ch in enumerate(cells) if ch=='1'}; pos0=-1
    for it in range(200000):
        snap=dict(tape); ex,ok=plus_q0(tape,pos0)
        if not ok: break
    pre=''.join(str(snap.get(i,0)) for i in range(min(min(snap),min(tape)),0))
    post=''.join(str(tape.get(i,0)) for i in range(min(min(snap),min(tape)),0))
    # pre words at overflow time: reparse pre into family words
    rd=tparse(post.lstrip('0'))
    print('ex',ex)
    print(' pre ',pre)
    print(' post',post, [ (PN[ROWS[r[-1]][1]], ' '.join(r)) for r in rd][:2])
