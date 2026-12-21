import sys,re
M='1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC'.split('_')
T={}
for s,r in enumerate(M):
    for b in (0,1):
        x=r[3*b:3*b+3]
        if x!='---': T[(s,b)]=(int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
tape=bytearray(1<<21);o=1<<20;pos=o;st=0;dir=0;hi=o;lo=o;last=None;lt=0
t1=int(sys.argv[1]); shown=0; cnt={}
def rule(s):
    m=re.search(r"(110)*11$",s)
    if not m: return None,None
    k=(len(m.group(0))-2)//3; p=s[:m.start()]
    if p.endswith('00') and k%2==0: return 'even',p+'110'*(k+1)+'11'
    if p.endswith('00') and k%2==1: return 'odd0',p[:-2]+'10'+'110'*(k+1)+'11'
    if p.endswith('1') and k%2==1: return 'odd1',p[:-1]+'0'+'110'*(k+1)+'11'
    return None,None
for t in range(t1):
    b=tape[pos]; w,d,n=T[(st,b)]
    if d!=dir and dir==1 and pos>=hi-2:
        s=''.join('01'[c] for c in tape[lo:pos]) + ('' if (st==2 and b==0) else '#'+'ABCDEF'[st]+str(b))
        if last is not None:
            r,pred=rule(last)
            if r and pred==s: cnt[r]=cnt.get(r,0)+1
            else:
                cnt['other']=cnt.get('other',0)+1
                if shown<int(sys.argv[2]):
                    i=0
                    while i<min(len(last),len(s)) and last[i]==s[i]: i+=1
                    j=0
                    while j<min(len(last),len(s))-i and last[-1-j]==s[-1-j]: j+=1
                    print(t-lt,'len',len(last),'->',len(s),'common prefix',i,'suffix',j, '|', last[max(0,i-6):len(last)-j] , '=>', s[max(0,i-6):len(s)-j], '| tail', s[len(s)-j:][:30]); shown+=1
        last=s; lt=t
    dir=d;tape[pos]=w;pos+=d;st=n;hi=max(hi,pos);lo=min(lo,pos)
print(cnt)
