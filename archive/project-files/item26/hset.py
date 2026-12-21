"""Which odd c0 make PS(0, c0) halt before the c-parity at pass starts changes?  (next of lean/Phases.lean)"""
def nxt(s):
    if s[0]=='PS':
        _,a,c=s
        if c<=1: return None
        if a==0 and c==2: return ('PS',0,5)
        if a==0: return ('PS',2,c-2)
        return ('Q',a-1,2,c)
    _,R,m,c=s
    if R>=1 and c>=3:
        j=min(R,(c-1)//2); return ('Q',R-j,m+2*j,c-2*j)
    if R==0 and c>=5: return ('PS',m+2,c-4)
    mm=m-2
    if R==0: return ('PS',0,[0,2*mm+8,2*mm+6,2*mm+11,2*mm+9][c])
    if R==1: return ('PS',2,2*mm+6 if c==1 else 2*mm+4)
    return ('Q',R-2,2,2*mm+8 if c==1 else 2*mm+6)
def stretch(c0):
    s=('PS',0,c0)
    while True:
        s=nxt(s)
        if s is None: return 'halt'
        if s[0]=='PS' and s[2]%2==0: return 'even'
        if s[0]=='PS' and s[1]==0: return 'odd-restart'
H=[c for c in range(3,1<<21,2) if stretch(c)=='halt']
print(H)
print([ (1<<(k+2))-2*k-3 for k in range(1,20)])
