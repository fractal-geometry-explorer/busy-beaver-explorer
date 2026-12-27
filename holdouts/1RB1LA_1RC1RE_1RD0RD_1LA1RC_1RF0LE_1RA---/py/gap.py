"""The way back over a string that stopped a collapse (../README.md, section "The way back over the string").

  python3 gap.py exact STRING GMAX   every gap left by one block of 2 to GMAX words, before STRING (K or I5): one exact run on
                                     blank tape, copied at each contact (../regular/gap.c)
  python3 gap.py jump SECONDS        the same run on blank tape by jumps (g2/levels.py, synth/passes.py); prints when the
                                     distance of the right end changes between even and odd
  python3 gap.py check               the first 692 checkpoints of the jump run against plain cell steps
Each step moves the head by one cell, so the parity of the steps between two checkpoints gives the parity of the distance.
A jump consists of ordinary answers, which move the right end by four cells each (lean/Gap.lean)."""
import os,re,subprocess,sys,tempfile,time
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,HERE); sys.path.insert(0,os.path.join(HERE,'g2')); sys.path.insert(1,os.path.join(HERE,'synth'))
from collapse import MARK,REAL,STRINGS,T,answer,cells,swept,words
X=answer(cells(REAL))[0][:-5]
def exact(name,gmax):
    e=swept(STRINGS[name]); assert e[:26]=='1'*13+'0'+'1'*5+'0'*7
    with tempfile.TemporaryDirectory() as d:
        subprocess.run(['gcc','-O2','-w','-o',d+'/gap',os.path.join(HERE,'../regular/gap.c')],check=True)
        print(subprocess.run([d+'/gap',str(gmax),'10000000'],input=f"{X+'1'+'0'*9+MARK} {len(X)} {'1'*13+'0'+'1'*7+e[26:]}",capture_output=True,text=True).stdout)
def start():
    s=Sim(); load(s,parse(words(X)+' 1'),parse('0^9 1^5 0^5 1^5 0^5 1^7'),4,0); return s
def big(t): return ' '.join(m.group(1)+'^'+(m.group(2) if len(m.group(2))<8 else '~1e%d'%(len(m.group(2))-1)) for m in re.finditer(r'(?<![\w^])([uwa])\^(\d+)',t) if int(m.group(2))>={'u':12,'w':6,'a':9}[m.group(1)])
def jump(wall):
    t0=time.time(); s=start(); st0=0; par=nj=trips=0; mark=1
    while time.time()-t0<wall:
        c=run_to_ckpt(s,maxmacro=2*10**7)
        if c is None:
            if s.halted: print('HALT after',trips,'trips'); return
            continue
        trips+=1
        if (s.steps-st0)%2: par^=1; print(f'trip {trips}: the distance changes its parity')
        if trips>=mark: print(f'{time.time()-t0:.0f} s, trip {trips}, jump {nj}: {big(c[0])[:200]}',flush=True); mark=10*trips
        st0=s.steps; p,lv=glv.split(c[0]); p,lv,_=passes.trim(p,lv)
        if len(lv)<2 or glv.cmax(lv)<=0: continue
        k=glv.cmax(lv); load(s,parse(glv.apply(p,lv,k)),[('1',1)],0,0); nj+=1; trips+=k; st0=s.steps
    print('end: trip',trips,'jump',nj,'no halt')
def check(n=692):
    c0=X+'1'+'0'*9+MARK; O=200; t=list('0'*O+c0+'0'*20000); i=O+len(X); q=4; hi=O+len(c0)-1; k=0; s=start(); ok=0; par=set()
    for _ in range(n):
        c=run_to_ckpt(s,2*10**7)
        while k<s.steps: a=T[q,t[i]]; t[i]=a[0]; i+=a[1]; q=a[2]; k+=1
        ok+= ''.join(t[:i+2]).lstrip('0')==cells(c[0])+'1' or ''.join(t).strip('0')==(cells(c[0])+cells(c[1])).strip('0')
    print(f'{ok} of {n} checkpoints agree, the last at step {k}')
if __name__=='__main__':
    a=sys.argv[1:]
    if a[0]=='exact': exact(a[1],int(a[2]))
    else:
        from trip import *
        import glv,passes
        jump(float(a[1])) if a[0]=='jump' else check()
