import os
# Write the Lean certificate (DeepMind's framework) for the run from state C of qi.
import sys, json
from engine import *
SRC_L=open(SRC).read().split('\n')
NS_OLD='BusyBeaver.M_1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RFHHH_0LD1RA'
TNF='1RB0LD_1RC1RE_1LA1RC_1RA0LC_0RFHHH_0LD1RB'
NS_NEW='BusyBeaver.M_'+TNF
def lw(w): return '['+','.join('I' if b else 'O' for b in w)+']'
def lruns(xs): return '['+','.join('(%s,%d)'%(lw(w),n) for w,n in xs)+']'
ST='ABCDEF'
def lcfg(c): return '⟨%s,%s,%s,.%s⟩'%(lruns(c[0]),lruns(c[1]),ST[c[2]],'left' if c[3]=='L' else 'right')
def lcmd(x):
    if x[0]=='m': return '.m .%s'%x[1]
    if x[0]=='s': return '.s .%s %d'%(x[1],x[2])
    if x[0]=='b':
        segs=x[2][0]
        return '.b %d [[%s]]'%(x[1],','.join('([%s],[%s])'%(','.join(map(str,ts)),','.join('(.%s,%d)'%(p,n) for p,n in xs)) for ts,xs in segs))
    raise Exception(x)
def main(cmdfile,out,chunk=150,limit=None,start='C'):
    cmds=[json.loads(l) for l in open(cmdfile)]
    if limit: cmds=cmds[:limit]
    # header: DM file up to (excluding) 'abbrev w0'
    stop=next(i for i,l in enumerate(SRC_L) if l.startswith('abbrev w0 '))
    head='\n'.join(SRC_L[:stop])
    head=head.replace(NS_OLD,NS_NEW)
    # their own machine statement stays (qi, target); add ours
    o=[head]
    o.append('-- The run of qi (mirror image of 1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RF---_0LD1RA) from the blank tape in state C.')
    o.append('-- Commands found by a driver written for this file; engine, macros and scans are DeepMind\'s, unchanged.')
    c=step(([],[],2,'R')) if start=='C' else ([],[],0,'R')
    o.append('def cfg_C : RMConfig := ⟨[],[],C,.right⟩')
    o.append('def cfg_0 : RMConfig := %s'%lcfg(c))
    chunks=[cmds[i:i+chunk] for i in range(0,len(cmds),chunk)]
    cur=c
    for k,ch in enumerate(chunks):
        nxt,i=run_cmds([tuple(x) if x[0]!='b' else ('b',x[1],[[ (ts,[tuple(y) for y in xs]) for ts,xs in x[2][0]]]) for x in ch],cur)
        assert nxt is not None,(k,i)
        o.append('def cfg_%d : RMConfig := %s'%(k+1,lcfg(nxt)))
        o.append('theorem chunk_%d_step : (cfg_%d.denote) [qi]⊢* (cfg_%d.denote) :=\n  step_chunk [\n    %s\n    ] (by decide +kernel)'%(k,k,k+1,',\n    '.join(lcmd(x) for x in ch)))
        cur=nxt
    if limit:
        open(out,'w').write('\n'.join(o)+'\nend '+NS_NEW+'\n'); return
    assert glider(cur)
    K=len(chunks)
    o.append('theorem glider_final : qJ cfg_%d = true := by decide +kernel'%K)
    if start=='A':
        o.append(FINAL_A.replace('@K@',str(K)).replace('@CHAIN@','\n'.join('  refine q1 chunk_%d_step ?_'%k for k in range(K))))
        o.append('end '+NS_NEW)
        open(out,'w').write('\n'.join(o)+'\n'); return
    chain='\n'.join('  refine q1 chunk_%d_step ?_'%k for k in range(K))
    qfc=QI_FROM_C.replace('@CHAIN@',chain)
    tpl=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'final_c.lean.tpl')).read()
    o.append(tpl.replace('@QI_FROM_C@',qfc))
    o.append('end '+NS_NEW)
    open(out,'w').write('\n'.join(o)+'\n')
FINAL_A='''
theorem init_eq_cfg_0 : cfg_0.denote = init [] := rfl
theorem tm17_nonhalt_ours : IsDoesNotHalt qi := by
  rcases qa5 glider_final with ⟨l, hglider⟩
  apply qB (l := l)
  rw [← init_eq_cfg_0, ← hglider]
@CHAIN@
  exact ⟨0, rfl⟩
'''
QI_FROM_C='''/-- qi started on the blank tape in state C never halts. -/
theorem qi_fromC_nonhalt :
    ∀ cfg, (cfg_C.denote [qi]⊢* cfg) → (step qi cfg).isSome := by
  rcases qa5 glider_final with ⟨l, hglider⟩
  apply qB (l := l)
  rw [← hglider]
  refine q1 cfgC_to_cfg0 ?_
@CHAIN@
  exact ⟨0, rfl⟩
'''
if __name__=="__main__":
    main(sys.argv[1],sys.argv[2],limit=int(sys.argv[3]) if len(sys.argv)>3 and sys.argv[3]!='0' else None,start=sys.argv[4] if len(sys.argv)>4 else 'C')
