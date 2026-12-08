# Build the near-miss data for the runner-and-wall page.
# For each frozen "2 0" emission of the three runs (item18-resonance emission logs): take the tape at the
# emission three before it (pmc frames, or a raw run for early ones), crop it right of every place the head reads
# in the window, and check with a cell-level run of the machine that the cropped tape gives the same block lists
# as the uncropped particle-model frames at every sweep start of the window.
import glob,os,gzip,json,sys
W=[[1,0],[1,-1],[0,0],[1,1],[1,0],[1,1]]; Mv=[[1,1],[-1,0],[1,-1],[-1,-1],[1,-1],[1,1]]; Nx=[[1,4],[2,-1],[0,3],[2,3],[5,0],[2,4]]
def tok2cells(tok):
    c=[]
    for b in tok:
        if b<0: c+= [1,1,1,0]*(-b)
        else: c+= [1]*b+[0]
    return c
def cells2tok(c):
    out=[];k=0
    for x in c:
        if x: k+=1; continue
        if k==3 and out and out[-1]<0: out[-1]-=1
        elif k==3 and len(out)>0: out.append(-1)
        else: out.append(k)
        k=0
    return out
def run(cells,ncyc,s=5,maxsteps=10**8,full=False):
    """cells: tape from the gadget's first cell; head on cell 1 in state F. Yields (steps, tokens, maxpos) at each sweep start."""
    PAD=4000; t=[0]*PAD+cells+[0]*(3000 if full else 8); base=PAD; p=base+1; lo=base; k=0; mx=p; R=len(t)-8
    frames=[(0,cells2tok(t[lo:R]),mx-base,0)]
    while len(frames)<ncyc:
        x=t[p]; nx=Nx[s][x]
        if nx<0: frames.append((k,'HALT',mx-base,lo-base)); break
        t[p]=W[s][x]; p+=Mv[s][x]; s=nx; k+=1
        if p<lo: lo=p
        if p>mx: mx=p
        if p>=R and not full: return frames,'CROP'
        if p>=len(t)-2: return frames,'OVER'
        if s==5 and t[p-1]==1 and all(v==0 for v in t[lo-1:p-1]):
            lo=p-1; frames.append((k,cells2tok(t[lo:R]),mx-base,lo-base))
    return frames,None
def strip(tok):  # drop trailing zero-length artefacts of the crop
    return tok
out=[]
names={'A':'1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE','F':'1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC','D':'1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---'}
for s,st in (('A',0),('F',5),('D',3)):
    L=[list(map(int,l.split())) for l in gzip.open('/mnt/project-files/item18-resonance/emissions_start%s_1e11.txt.gz'%s,'rt')]
    idx=[i for i,l in enumerate(L) if l[4]==2 and l[5]==0]
    for n in idx:
        nmstep=L[n][1]+1; s0=L[n-3][1]+1; s1=L[n+2][1]+1
        fn=glob.glob('/tmp/rw/frames/%s_%d.txt'%(s,L[n][0]))[0]
        F=[list(map(int,l.split())) for l in open(fn)]
        if F[0][0]!=s0:
            # early event: raw run from blank to step s0 (sweep start)
            t=[0]*20000; p=10000; q=st; lo=p; k=0
            while k<s0: x=t[p]; t[p]=W[q][x]; p+=Mv[q][x]; q=Nx[q][x]; lo=min(lo,p); k+=1
            assert q==5 and t[p-1]==1
            hi=max(i for i in range(len(t)) if t[i])+1
            F=[[s0,0,0]+cells2tok(t[p-1:hi]+[0])]
            # extend frames with a raw run (no crop) for the comparison
            fr,_=run(tok2cells(F[0][3:]),400,full=True)
            F=[[s0+a,0,0]+b for a,b,_,_ in fr if b!='HALT']
        start=F[0][3:]
        ncyc=[i for i,f in enumerate(F) if f[0]==s1][0]+25
        nmi=[i for i,f in enumerate(F) if f[0]==nmstep][0]
        crop=len(tok2cells(start))
        for extra in (120,400,1500,6000,30000):
            # cut the start tape 'extra' cells right of the near miss position in the start frame
            tok=F[nmi][3:]; i=2
            while tok[i]<0 or tok[i]%2: i+=1
            nmcell_at_nm=len(tok2cells(tok[:i]))
            # in the start frame the left end is further right by the number of absorptions: find by suffix
            suf=tok[i:]; sc=len(tok2cells(suf)); tot0=len(tok2cells(start))
            nmcell=tot0-sc   # cells from the start's left end to the "2" (frozen suffix unchanged)
            cut=min(tot0,nmcell+extra)
            cells=tok2cells(start)[:cut]
            fr,why=run(cells,min(ncyc,len(F)),full=(cut==tot0))
            if why=='CROP': continue
            ok=True
            for (k,tk,_,_),f in zip(fr,F):
                if k+s0!=f[0]: ok=False;break
                full=tok2cells(f[3:]); c=tok2cells(tk) if tk!='HALT' else []
                while full and full[-1]==0: full.pop()
                while c and c[-1]==0: c.pop()
                m=len(c) if cut==tot0 else len(c)-60
                if full[:m]!=c[:m] or (cut==tot0 and full!=c): ok=False;break
            if ok: break
        assert ok, (s,n)
        e=[i for i,(k,tk,_,_) in enumerate(fr) if tk[0]==4 and tk[1]==2]
        tk=fr[nmi][1]; i=2
        while tk[i]<0 or tk[i]%2: i+=1
        assert tk[i]==2 and tk[i+1]==0
        nmcell=fr[nmi][3]+len(tok2cells(tk[:i]))
        out.append(dict(full=(cut==tot0),run=s,machine=names[s],nmstep=nmstep,startstep=s0,cycles=len(fr),start=cells2tok(cells),
                        nmcell=nmcell,nmcycle=nmi,emissions=e,maxread=max(m for _,_,m,_ in fr)))
        print(s,nmstep,'cut',cut,'of',tot0,'nm',nmcell,'cycles',len(fr),'em',[x-nmi for x in e],file=sys.stderr)
json.dump(out,open('/mnt/project-files/runner-wall-page/nearmiss.json','w'))
