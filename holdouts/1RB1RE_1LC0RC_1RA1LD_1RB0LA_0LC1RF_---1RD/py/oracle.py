"""run the machine on a small chunk-list tape for one sweep (to the next D-at-left-end moment) and parse"""
import re
M='1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD'
T={}
for s in range(6):
    for b in range(2):
        t=M[7*s+3*b:7*s+3*b+3]
        T[(s,b)]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
TOK={'a':'10','b':'1110','<5>':'111110'}
def wbits(w):
    out='';i=0
    while i<len(w):
        if w[i]=='E': out+='1'*int(w[i+1:]); break
        if w[i]=='<': j=w.index('>',i); out+='1'*int(w[i+1:j])+'0'; i=j+1; continue
        out+=TOK[w[i]]; i+=1
    return out
def bits(cs): return '0'+''.join(wbits(w)+'111010'*n for w,n in cs)
def parse_bits(s):
    s=s.rstrip('0') if s.rstrip('0') else '0'
    assert s[0]=='0'; s=s[1:]
    t=[]
    for m in re.finditer(r'1*0|1+$',s):
        g=m.group(0)
        if g.endswith('0'):
            k=len(g)-1; t.append({1:'a',3:'b'}.get(k,'<%d>'%k))
        else: t.append('E%d'%len(g))
    cs=[];w=[];i=0
    while i<len(t):
        if t[i]=='b' and i+1<len(t) and t[i+1]=='a':
            n=0
            while i+1<len(t) and t[i]=='b' and t[i+1]=='a': n+=1;i+=2
            cs.append((''.join(w),n)); w=[]
        else: w.append(t[i]); i+=1
    cs.append((''.join(w),0)); return cs
def one(cs,maxsteps=10**7):
    s=bits(cs); pad=50
    tape=[0]*pad+[int(c) for c in s]+[0]*pad
    h=pad; st=3; lo=h; k=0
    while k<maxsteps:
        x=tape[h]; tr=T[(st,x)]
        if tr is None: return ('HALT',k)
        tape[h]=tr[0]; h+=tr[1]; st=tr[2]; k+=1
        if h<0 or h>=len(tape)-1:
            tape=[0]*pad+tape+[0]*pad; h+=pad; lo+=pad
        lo=min(lo,h)
        if st==3 and h<=lo and tape[h]==0:
            return k, parse_bits(''.join(map(str,tape[h:])))
    return None
if __name__=='__main__':
    import sys
    print(one(eval(sys.argv[1])))
