exec(open('gen_exits.py').read().split("todo=[(k,tuple(v))")[0])
Zs={'Zb0':[1,1,1,0,0]+[1]*10,'Zb3':[0,0,1,1,1,0,0,0]+[1]*10,'Zc1':[1,1,1,0]+[1]*10,'Zc2':[1]*13,'Zc3':[1,1,1,0,0,0]+[1]*10}
for zn,Z in Zs.items():
    for e in 'm012':
        o=stable(e,Z).pop()
        if o[0]!='done': print(zn,e,o[0]); continue
        P=list(o[1]); f=None
        for a in 'm0123':
            for b in 'm0123':
                if P==[1,0]+Rl[a]+Rl[b]+[1]: f=(a,b)
        print(zn,e,'-> d0',f[1-1] if f else None,'low ws digit',f[1] if f else None, '' if f else P)
