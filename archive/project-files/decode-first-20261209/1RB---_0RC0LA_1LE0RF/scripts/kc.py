import sys
for line in sys.stdin:
    p=line.split()
    if len(p)<3 or p[0]=='halted': print(line.strip()); continue
    ks=[(int(x)-2)//3 if (int(x)-2)%3==0 else 'r%s'%x for x in p[2:]]
    out=[];i=0
    while i<len(ks):
        j=i
        while j<len(ks) and ks[j]==ks[i]: j+=1
        out.append(str(ks[i]) if j-i<3 else '%s^%d'%(ks[i],j-i)); out+= [str(ks[i])]*(j-i-1) if j-i==2 else []
        i=j
    print(p[0],p[1],' '.join(out))
