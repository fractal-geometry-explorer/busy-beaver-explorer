import os
W=os.environ.get('LAP_WORK','/tmp/lap')  # scratch folder holding the compiled c/ programs (see README)
import re,subprocess,os
M="1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF"
def A(s):
    j=0
    while True:
        while s[j]==1: j+=1
        if s[j+1]==1: s[j+1]=0; return j+1
        s[j+1]=1; j+=2
def B(s):
    j=0
    while True:
        while s[j]==0: j+=1
        if s[j+1]==0: s[j+1]=1; return j+1
        s[j+1]=0; j+=2
def parse_dump(line):
    """dump line -> list of (word, k) segments L->R (words are 12-cell strings)"""
    body=line.split('|',1)[1].replace('<>',' ')
    segs=[]
    for tok in body.split():
        m=re.match(r'\((\d+)\)\^(\d+)$',tok)
        if m: segs.append((m.group(1),int(m.group(2))))
        else: segs.append((tok,1))
    return segs
def letters(segs):
    """segments L->R -> RLE list of letter-words read R->L: [(letterword, k)], after dropping the final two cells and blanks."""
    m={'11':'1','01':'0','10':'x','00':'y'}   # key = bit+const
    # strip blanks
    segs=[list(x) for x in segs]
    while segs and set(segs[-1][0])=={'0'}: segs.pop()
    w,k=segs[-1]
    if k>1: segs[-1][1]=k-1; segs.append([w,1])
    segs[-1][0]=segs[-1][0].rstrip('0')
    while set(segs[0][0])=={'0'}: segs.pop(0)
    w,k=segs[0]
    if k>1: segs[0][1]=k-1; segs.insert(0,[w,1])
    segs[0][0]=segs[0][0].lstrip('0')
    while len(segs)>1 and segs[-1][1]==1 and len(segs[-1][0])<2 and segs[-2][1]>=1:
        w2,k2=segs[-2]
        if k2>1: segs[-2][1]=k2-1; segs[-1][0]=w2+segs[-1][0]
        else: segs[-2][0]=w2+segs[-1][0]; segs.pop()
    out=[]; pend=''   # pend: cells already taken from the right, not yet paired (at most 1 cell), it is the 'bit' cell
    tail=None
    def emit(word,k):
        if not word or k==0: return
        if out and out[-1][0]==word: out[-1][1]+=k
        else: out.append([word,k])
    def lit(cells):
        nonlocal pend
        s=cells+pend; pend=''
        i=len(s)
        res=''
        while i>=2:
            res+=m[s[i-1]+s[i-2]]; i-=2
        pend=s[:i]
        for ch in res: emit(ch,1)
    first=True
    for w,k in reversed(segs):
        if first:
            # drop last two cells
            assert len(w)>=2, w
            tail=w[-2:]; w=w[:-2]; first=False
            lit(w); continue
        if k<4: 
            for _ in range(k): lit(w)
            continue
        if pend:
            # w^k p = w[:-1]... handle: one literal copy on the right, then rotated run, then one literal on the left
            p=pend
            lit(w)          # consumes pend, leaves a new pend (1 cell) since len(w) even
            r=w[-1]+w[:-1]  # rotated word L->R
            assert pend==w[0]
            # middle: (k-2) copies of r, pend stays w[0]
            lw=''.join(m[r[i-1]+r[i-2]] for i in range(len(r),0,-2))
            emit(lw,k-2)
            lit(w)
        else:
            lw=''.join(m[w[i-1]+w[i-2]] for i in range(len(w),0,-2))
            emit(lw,k)
    if pend: emit(m[pend+'1'],1)   # leftmost bit with blank const: treat const as 1
    return tail,out
def norm(rle):
    """merge literal letters into strings between big runs; reduce run words to primitive period"""
    res=[]; cur=''
    for w,k in rle:
        if k>=4:
            # primitive root
            for p in range(1,len(w)+1):
                if len(w)%p==0 and w[:p]*(len(w)//p)==w: w,k=w[:p],k*(len(w)//p); break
            if cur: res.append(cur); cur=''
            res.append((w,k))
        else: cur+=w*k
    if cur: res.append(cur)
    return res
def show(n):
    return ' '.join(x if isinstance(x,str) else '(%s)^%d'%x for x in n)
def cells_from_letters(parts,tail):
    """parts: list R->L of str (letters 0/1 only) or (word,k). returns TAPE segments text (L->R)."""
    lines=[]
    for p in reversed(parts):
        if isinstance(p,str):
            if p: lines.append('lit '+''.join('1'+b for b in reversed(p))+' 1')
        else:
            w,k=p
            lines.append('run '+''.join('1'+b for b in reversed(w))+' %d'%k)
    lines.append('lit %s 1'%tail)
    return '\n'.join(lines)+'\n'
def run_macro(tapefile, lmax, lfrom=0, lcnt=10**9, levery=0):
    env=dict(os.environ,TAPE=tapefile,LMAX=str(lmax),LFROM=str(lfrom),LCNT=str(lcnt),LEVERY=str(levery))
    o=subprocess.run([W+'/lapmacro',M,'12','1e18'],capture_output=True,text=True,env=env).stdout
    return [l for l in o.splitlines()]
