import sys
bg=int(sys.argv[1]); every=int(sys.argv[2]) if len(sys.argv)>2 else 1
for i,line in enumerate(sys.stdin):
    if i%every: continue
    p=line.split()
    if len(p)<5: print(line.strip()); continue
    t=p[-1]; g=[len(x) for x in t.split('0')]
    out=[];k=0
    for x in g:
        if x==bg: k+=1
        else:
            if k: out.append(f'[{k}]'); k=0
            out.append(str(x))
    if k: out.append(f'[{k}]')
    print(p[0],p[1],p[2],len(t),' '.join(out))
