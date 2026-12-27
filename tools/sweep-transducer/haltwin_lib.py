import sys
def first_contact(T, d, Lseq, sym):
    """Simulate a cell entered with near-side crossing Lseq; stop at first far exit. Return 'halt', or None."""
    st=Lseq[0]; li=1
    while True:
        tr=T[(st,sym)]
        if tr is None: return 'halt'
        w,mv,ns=tr; sym=w
        if mv==d: return None
        if li>=len(Lseq) or Lseq[li]!=ns: return 'mismatch'
        li+=1
        if li>=len(Lseq): return 'mismatch'
        st=Lseq[li]; li+=1
