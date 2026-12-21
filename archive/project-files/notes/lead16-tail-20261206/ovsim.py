import sys
M='1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---'.split('_')
PRE='1010101101010110'
def run(n,S,pre=PRE,maxn=10**6,M=M):
    t=dict(enumerate(pre+'1010'*n+'11'+S)); h=len(pre)+4*n; q='C'; k=0; seenA1=False
    while k<maxn:
        y=t.get(h,'0'); a=M[ord(q)-65][3*int(y):3*int(y)+3]
        if a[2]=='-': return 'HALT'
        if q=='A' and y=='1': seenA1=True
        t[h]=a[0]; h+=1 if a[1]=='R' else -1; q=a[2]; k+=1
        if q=='C' and seenA1 and k>50:
            lo=min(p for p in t if t[p]=='1'); s=''.join(t.get(p,'0') for p in range(lo,max(t)+1))
            if not s.startswith(pre): continue
            i=len(pre); L=''
            while s[i:i+4] in('1010','1000'): L+= '1' if s[i:i+4]=='1010' else '0'; i+=4
            if h-lo==i and s[i:i+2]=='11': return k, lo, L, s[i+2:]
    return 'maxn'
if __name__=='__main__':
    S='0101101010101011010001000000010101000101100001000101'
    print(run(17,S))
