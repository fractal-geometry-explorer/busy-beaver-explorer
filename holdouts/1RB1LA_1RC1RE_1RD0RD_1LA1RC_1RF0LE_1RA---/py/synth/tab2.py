"""Table of collapses:  python3 tab2.py N1 N2 [PREFIX]  reads PREFIX{n}.txt (default oN.txt), the output of
  SNAP=1.1 SNAP0=1e5 msimh MACHINE 24 1e18 cN.cfg 0 r 40
and prints, for each N, the number of collapses seen (a run of 100 or more zeros appears), the blocks before the first
one, and the runs of w and the number of blocks at the end."""
import sys,re,summ
def runs(s,ks,thr): return [int(m.group(2)) for m in re.finditer(r'(?<![\w^])([uwa10])\^(\d+)',s) if m.group(1) in ks and int(m.group(2))>=thr]
pref=sys.argv[3] if len(sys.argv)>3 else 'o'
for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
    ncol=0; inz=False; pre=None; first=None; lastw=None; lastu=None; z=0
    for line in open(f'{pref}{n}.txt'):
        if not line.startswith('SNAP'): continue
        try: st,(steps,hd,l,r)=summ.big(line)
        except Exception: continue
        zr=runs(l+' '+r,'0',100)
        if zr and not inz:
            ncol+=1; inz=True
            if first is None: first=(int(steps),pre)
        if not zr: inz=False
        if len(r)<40 and not zr: pre=runs(l,'u',12)
        lastw=runs(l,'w',3); z=sum(zr); lastu=runs(l,'u',12)
    f=f'{first[0]:.1e} top {first[1][-1] if first[1] else None} blocks {len(first[1])}' if first else 'none'
    print(f'{pref}{n:3d} mod7={n%7} collapses {ncol} first {f} | end: zeros {z} w {lastw} live-levels~{len(lastu)}')
