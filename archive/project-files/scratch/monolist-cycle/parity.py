import sys,re
M='1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC'.split('_')
T={}
for s,r in enumerate(M):
    for b in (0,1):
        x=r[3*b:3*b+3]
        if x!='---': T[(s,b)]=(int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
tape=bytearray(1<<20);pos=1<<19;st=0;lo=hi=pos
pat=re.compile(r'^01((?:001)*)((?:0001(?:001)*)*)01((?:001)*)0*$')
ev=od=bad=0; frontodd=0; cntodd=0
for t in range(int(sys.argv[1])):
    b=tape[pos]
    if st==1 and b==0 and tape[pos-1]==1 and tape[pos-2]==1 and tape[pos+1]==1:
        r=''.join('01'[c] for c in tape[pos:hi+1])
        m=pat.match(r)
        if m:
            ents=[len(e)//3 for e in re.findall(r'0001((?:001)*)',m.group(2))]
            if len(m.group(1))//3%2: frontodd+=1
            if len(m.group(3))//3%2: cntodd+=1
            if all(e%2==0 for e in ents): ev+=1
            else: od+=1; 
        else: bad+=1
    w,d,n=T[(st,b)]; tape[pos]=w;pos+=d;st=n;lo=min(lo,pos);hi=max(hi,pos)
print('boundary configs: all entries even',ev,'some odd',od,'unparsed',bad,'front odd',frontodd,'counter odd',cntodd)
