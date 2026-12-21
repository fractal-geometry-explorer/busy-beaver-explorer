import sys; sys.path.insert(0,'/tmp/wc'); from m2rle import T
for nl in range(2,6):
  for nr in range(1,3):
    tape={i:1 for i in range(-nl,0)}; tape[-nl-1]='U'; tape[0]=0
    for i in range(1,nr+1): tape[i]=1
    tape[nr+1]='U'
    h=0;q='C';n=0;ok=True
    while True:
        s=tape.get(h,'U')
        if s=='U': ok=False; break
        w,d,q=T[(q,s)]; tape[h]=w; h+=d; n+=1
        if q=='C' and tape.get(h)==0 and n>0: break
        if n>100: ok=False;break
    print(nl,nr,ok,n,h,[tape[i] for i in sorted(tape)])
