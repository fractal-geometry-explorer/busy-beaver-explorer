import io,contextlib,sys
with contextlib.redirect_stdout(io.StringIO()):
    from f248 import build,T
    from d3case import tk, first
def zone(ws,d0,steps,Z=16,W=40):
    tape,L=build(tk(ws,d0)); h=-1;q=0
    P=-Z  # zone starts Z cells left of the frozen head
    inside=True; out=[]
    def snap(): return ''.join(('['+'ABCDEF'[q]+']' if i==h else '')+str(tape.get(i,0)) for i in range(P,P+W))
    out.append((0,snap()))
    for st in range(steps):
        b=tape.get(h,0);w,d,nq=T[(q,b)];tape[h]=w;h+=d;q=nq
        now = h>=P
        if now!=inside:
            out.append((st,('IN ' if now else 'OUT'),snap())); inside=now
    return out
ws,d0,steps=sys.argv[1],sys.argv[2],int(sys.argv[3])
print(first(tk(ws,d0)))
for o in zone(ws,d0,steps): print(*o)
