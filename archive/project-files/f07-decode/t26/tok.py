import re,sys
def tokens(s):
    # greedy tokenization from left: (10)^n runs, 1^n runs, 0 singles
    out=[];i=0;n=len(s)
    while i<n:
        if s.startswith('10',i) and s.startswith('1010',i):
            j=i
            while s.startswith('10',j): j+=2
            # don't eat a '10' that is followed by 0 when ... keep simple
            out.append('(10)^%d'%((j-i)//2)); i=j
        elif s[i]=='1':
            j=i
            while j<n and s[j]=='1': j+=1
            out.append('1^%d'%(j-i) if j-i>1 else '1'); i=j
        else:
            j=i
            while j<n and s[j]=='0': j+=1
            out.append('0^%d'%(j-i) if j-i>1 else '0'); i=j
    return out
lines=open(sys.argv[1]).read().split('\n')
for a,b in zip(lines,lines[1:]):
    if a.startswith('S') and b.startswith('R'):
        t=tokens(b[2:])
        print(a.split('|')[0], ' '.join(t[-int(sys.argv[2]):]))
