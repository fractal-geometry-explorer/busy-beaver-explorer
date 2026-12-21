# For each near-miss frame dump: locate the frozen "2 0" in cells from the left end at the near-miss emission.
import glob,os,sys
def cells(tok):
    n=0
    for b in tok: n+= 4*(-b) if b<0 else b+1
    return n
for fn in sorted(glob.glob('/tmp/rw/frames/*.txt')):
    s,cn=os.path.basename(fn)[:-4].split('_'); cn=int(cn)
    F=[list(map(int,l.split())) for l in open(fn)]
    import gzip
    L={int(l.split()[0]):int(l.split()[1]) for l in gzip.open('/mnt/project-files/item18-resonance/emissions_start%s_1e11.txt.gz'%s,'rt')}
    st=L[cn]+1
    for fr in F:
        if fr[0]==st: break
    cn=fr[1]
    tok=fr[3:]
    assert tok[0]==4 and tok[1]==2, tok[:4]
    # first even block after index 1
    i=2
    while tok[i]<0 or tok[i]%2: i+=1
    assert tok[i]==2 and tok[i+1]==0,(tok[i-2:i+3])
    pos=cells(tok[:i]); tot=cells(tok)
    em=[f[1] for f in F if f[3]==4 and f[4]==2]
    print(s,cn,'nm cell',pos,'tape',tot,'frames',len(F),'emissions at',[e-cn for e in em], 'tokens to nm',i)
