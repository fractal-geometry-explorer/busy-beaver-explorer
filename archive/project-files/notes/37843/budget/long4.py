import sys,time,re; sys.path.insert(0,'/tmp')
from sim3 import Sim4, show
s=Sim4(); R=int(sys.argv[1]); t0=time.time(); last=0; prevq=True
out=open(sys.argv[2],'a')
seenw=set()
pat=re.compile(r'"[01]*1111|\d "111')
while s.rounds<R and not s.halted:
    s.step_any()
    sh=show(s.main)
    mm=pat.search(sh)
    if mm:
        i=mm.start()
        out.write('1111 r=%d steps=%d m=%s ctx=%s\n'%(s.rounds,s.steps,sh.split()[0],sh[max(0,i-150):i+80])); out.flush()
    if time.time()-last>300:
        last=time.time()
        out.write('prog r=%d steps=%.4e t=%.0f ntok=%d K=%d tj=%d %s\n'%(s.rounds,s.steps,last-t0,len(s.main),s.K,s.tjumps,sh[:300])); out.flush()
    for mw in re.finditer(r'(\S+ )?("[01]+") (\|)', sh):
        key=(mw.group(2))
        if key not in seenw:
            seenw.add(key); j=mw.start()
            out.write('WORDSEP %s r=%d steps=%d m=%s ctx=%s\n'%(key,s.rounds,s.steps,sh.split()[0],sh[max(0,j-150):j+80])); out.flush()
    q='"' in sh
    if not q and prevq:
        out.write('PURE r=%d steps=%.4e K=%d %s\n'%(s.rounds,s.steps,s.K,sh[:4000])); out.flush()
    prevq=q
out.write('END halted=%s r=%d steps=%d\n'%(s.halted,s.rounds,s.steps)); out.flush()
