from tm import parse
import sys
SEG='1001100101010110101010101000010101010100'
import os
B=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','holdouts')+'/'
def L(c): return '['+', '.join('true' if x else 'false' for x in c)+']'
def gen(M,ns,seg,hp,s0,desc):
    T=parse(M); t=[int(c) for c in seg]; p=hp; st=s0; n=0
    while True:
        tr=T[(st,t[p])]
        if tr is None: break
        w,d,nx=tr;t[p]=w;p+=d;st=nx;n+=1
        assert 0<=p<len(seg)
    pre=[int(c) for c in seg]
    lw=pre[:hp][::-1]; rr=pre[hp:]; lw2=t[:p][::-1]; rr2=t[p:]
    S='ABCDEF'
    s=f'''import Machine

/-!
# {M}: a halting seed made of the gas's own defects

The {len(seg)}-cell segment `{seg}` with the head in state {S[s0]} on cell {hp} (counted from 0 at the left) halts after
{n} steps, whatever the tape outside the segment. {desc} Every defect in it occurs in the run, so no rule about single
defects can exclude a halt: what has kept the run from halting so far is which arrangements of defects occur.
Found by `tools/defectgas/typeb.py`; the proof is `rfl` (kernel).
-/

namespace {ns}
open TM

set_option maxRecDepth 100000 in
/-- The halting seed: from this segment, with any tape around it, the machine halts after {n} steps. -/
theorem halting_seed (L R : Tape) :
    steps {n} ⟨app {L(lw)} L, app {L(rr)} R, .{S[s0]}⟩ =
      some ⟨app {L(lw2)} L, app {L(rr2)} R, .{S[st]}⟩ ∧
    step ⟨app {L(lw2)} L, app {L(rr2)} R, .{S[st]}⟩ = none := ⟨rfl, rfl⟩

end {ns}
'''
    open(B+M+'/lean/Seed.lean','w').write(s); print(M,n)
gen('1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA','H144929',SEG,5,3,"The head, moving left, has just reached the pair `0011` in the phase that turns back: it turns, leaving `000`, bounces among the defects to its right (`11`, `0000`), and comes back to the `000` in phase D.")
gen('1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---','H25733',SEG,5,2,"It is the seed of 1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA, unchanged: the head, moving left, turns at the pair `0011` leaving `000`, bounces among the defects to its right and comes back to the `000` in phase C.")
gen('1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF','H51276',SEG[::-1],len(SEG)-1-5,1,"It is the mirror image of the seed of 1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA: the head, moving right, turns at the pair `1100` leaving `000`, bounces among the defects to its left and comes back to the `000` in phase B.")
gen('1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB','H138104','010101010101001001010110101010101010',3,1,"The head, moving right, crosses `00100` and turns at `11`; on its way back it turns again inside the rewritten `00100`, which leaves `1100` behind it with the head on its right; it bounces off the `11` once more and comes back moving left in state C, which halts at `1100`. The words `00100` and `11` both occur in the run.")
