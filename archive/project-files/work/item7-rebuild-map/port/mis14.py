import sys; sys.path.insert(0,'/home/user/work/port')
import vis14
def enc(t): return ''.join('100' if c=='1' else '000' for c in t)
def run(left, H, Vbits, lim=10**5):
    """left cells (top first), gap '0', header H, V bits low first; return visits after the first tick"""
    R=''.join('01' if v else '11' for v in Vbits)+'1'
    tape=left+'0'+H+R
    c=vis14.rb.setup(tape, len(left)+1)
    tab=c.tab; out=[]; steps=0
    while steps<lim:
        i=c.pos+c.off
        if i<1 or i>=len(c.c)-1: c.grow(); i=c.pos+c.off
        tr=tab[2*c.state+c.c[i]]
        if tr is None: return out+['HALT']
        c.c[i]=tr[0]; c.pos+=tr[1]; c.state=tr[2]; steps+=1
        c.lo=min(c.lo,c.pos); c.hi=max(c.hi,c.pos)
        if c.state==vis14.ST and vis14.cells(c,c.pos,c.pos+11) in vis14.HD and not c.get(c.pos-1):
            L=vis14.cells(c,c.lo,c.pos-1).lstrip('0'); Rr=vis14.cells(c,c.pos+11,c.hi+1).rstrip('0')
            return (steps, L, vis14.cells(c,c.pos,c.pos+11), Rr)
    return None
if __name__=='__main__':
    H='01101011101'
    for T in ['1001','1','11','101','1000']:
        for o in (1,2):
            for w in (0,2):
                left=enc(T)[:len(enc(T))-o]+'100'*w
                r=run(left,H,[1,0,1])
                print(T,o,w, left.rjust(24), '->', r[1].rjust(26) if r else r, r[0] if r else '', r[3][:8] if r else '')
