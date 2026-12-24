"""List-level model of one base-map step g of 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB.
A word is a sorted list S of slots: the tape is 1s except for a 0 at cell 3*s for s in S (cells counted from the left end).
scan(S) walks the zeros from the right with a quota Q of 'fixed' positions; the first zero reached with Q == 0 is the
lowest set digit.  g clears it and sets every empty digit position passed on the way (a binary decrement)."""
def scan(S):
    Q=2; empties=[]
    for i in range(len(S)-1,-1,-1):
        z=S[i]
        if Q==0: return ('dec',i,empties)
        if i==0: return ('left',Q,empties)
        gap=z-S[i-1]
        p=z-2
        while p>S[i-1]:
            if Q>0: Q-=1
            if Q==0: empties.append(p)
            p-=2
        if gap%2==0:
            if Q>0: Q-=1
        else:
            Q=max(Q+1,2)
def g_model(S):
    r=scan(S)
    if r[0]!='dec': return r
    _,i,emp=r
    return ('ok',sorted(S[:i]+S[i+1:]+emp))
