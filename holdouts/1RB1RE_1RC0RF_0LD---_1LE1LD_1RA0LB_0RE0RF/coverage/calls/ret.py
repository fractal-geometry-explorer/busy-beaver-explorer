import random, re, sys
M='1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF'
T={}
for i,t in enumerate(M.split('_')):
    for b in (0,1):
        x=t[3*b:3*b+3]
        T[(i,b)]=None if x[2]=='-' else (int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
def D(n): return '1'+'11'*n+'00'
def run(r, lim=10**6):
    tape=list(map(int,'0100'+r)); pos=0; q=0; steps=0
    while steps<lim:
        if pos<0: return ('exit', 'ABCDEF'[q], ''.join(map(str,tape)), steps)
        if pos>=len(tape): tape.append(0)
        b=tape[pos]; t=T[(q,b)]
        if t is None: return ('halt',None,None,steps)
        tape[pos]=t[0]; pos+=t[1]; q=t[2]; steps+=1
    return ('lim',None,None,steps)
LRX=re.compile(r'^(1(11)*00|10|1)*0*$')
if __name__=='__main__':
    random.seed(int(sys.argv[1])); N=int(sys.argv[2])
    from collections import Counter
    C=Counter(); bad=[]
    for _ in range(N):
        ws=[random.choice(['D','D','D','10','1']) for _ in range(random.randint(0,8))]
        r=''.join(D(random.randint(0,5)) if w=='D' else w for w in ws)
        res=run(r)
        if res[0]!='exit': C[res[0]]+=1; bad.append((r,res[0])); continue
        out=res[2]
        # out is the tape from start cell; the leftmost cell (start) was written...
        C[(res[1], out[:4])]+=1
    print(C.most_common(30)); print(bad[:10])

def tok(s):
    s=s+'000'; out=[]; i=0
    while i<len(s) and s[i:].strip('0'):
        m=re.match(r'1(11)*00',s[i:])
        if m: n=(len(m.group())-3)//2; out.append('D%d'%n); i+=len(m.group()); continue
        if s[i:i+2]=='10': out.append('10'); i+=2; continue
        if s[i]=='1': out.append('1'); i+=1; continue
        out.append('?'+s[i:]); break
    return out
