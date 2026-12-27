"""Write ../lean/PortsGen.lean: the six port families prefix (011)^m tail, for every m.

Usage: python3 portgen.py > ../lean/PortsGen.lean   (needs symrun.py and symcall.py, small simulators on known cells)
"""
import sys
from symcall import symcall
from symrun import symrun
def B(x): return 'true' if x else 'false'
def Ls(xs): return '['+', '.join(B(x) for x in xs)+']'
def bits(s): return [int(c) for c in s]

PREF={'1011':dict(c0n=22, Lc=[0,0,0]), '111':dict(c0n=17, Lc=[1,0])}
def c0(prefix):
    n,s,p,L,R=symrun([1,0],bits(prefix)+[0,1],'F',lambda s,p,n: p==len(prefix) and s=='C' and n>3)
    assert L[:3]==[0,1,1] and R==[0,1]
    return n, L[3:]          # left = [0,1,1] ++ Lc ++ (cons b L)
def fin(Lc):
    n,s,p,L,R=symrun(Lc+[1],[1,0,0,0],'A',lambda s,p,n: p==-len(Lc)-1 and s=='A')
    n0,_,_,_,R0=symrun(Lc+[0],[1,0,0,0],'A',lambda s,p,n: p==-len(Lc)-1 and s=='A')
    assert n==n0 and R[1:]==R0[1:]
    return n, R[1:]          # right after b
def tail(t):
    segs=symcall([0,1,1],bits(t),'C',len(t),lambda s,p,n,tp: s=='A' and p==0 and [tp.get(i) for i in (0,1,2)]==[1,0,0] and [tp.get(i) for i in (-1,-2,-3)]==[0,1,1])
    return segs

def family(name, prefix, t):
    n0, Lc = c0(prefix); nf, fout = fin(Lc); segs = tail(t)
    ncalls = sum(1 for s in segs if s[0]=='CALL')
    Xs = ['X%d'%i for i in range(ncalls+1)]
    hyps = ' '.join('(h%d : Call X%d X%d)'%(i+1,i,i+1) for i in range(ncalls))
    # the final right list after the tail stop: [1,0,0] ++ tv
    lastL, lastR, st, pos = segs[-1][1]
    assert st=='A' and pos==0 and lastL[:3]==[0,1,1] and len(lastL)==3 and lastR[:3]==[1,0,0], segs[-1]
    tv = lastR[3:]
    Xl = Xs[-1]
    out_word = 'app %s (rep m [false, true, false] (app %s %s))' % (Ls(fout[2:]+[1,0]), Ls(tv), Xl)
    # check: fout begins with [0,0]
    assert fout[:2]==[0,0]
    lines=[]
    lines.append('/-- The port family `%s(011)^m%s`: one call, %d nested call%s on what follows. -/' % (prefix, t, ncalls, '' if ncalls==1 else 's'))
    lines.append('theorem l_%s (m : Nat) (%s : Tape) %s :' % (name, ' '.join(Xs), hyps))
    lines.append('    Call (app %s (rep m [false, true, true] (app %s X0))) (%s) := by' % (Ls(bits(prefix)), Ls(bits(t)), out_word))
    lines.append('  intro b L')
    Lc_t = 'app %s (cons b L)' % Ls(Lc)
    Lr = 'rep m [false, true, true] (%s)' % Lc_t
    lines.append('  have c0 : steps %d ⟨app [true, false] (cons b L), app %s (app [false, true] (rep m [true, false, true] (app %s X0))), .F⟩ =' % (n0, Ls(bits(prefix)), Ls(bits(t)[2:])))
    lines.append('      some ⟨app [false, true, true] (%s), app [false, true] (rep m [true, false, true] (app %s X0)), .C⟩ := rfl' % (Lc_t, Ls(bits(t)[2:])))
    lines.append('  rw [← rotP] at c0')
    lines.append('  have c1 := loopR_C m (%s) (app %s X0)' % (Lc_t, Ls(bits(t)[2:])))
    seq=['c0','c1']; xi=0; ci=2
    cur_left=[0,1,1]; cur_right=bits(t); cur_state='C'
    for seg in segs:
        if seg[0]=='CALL':
            continue
        n,(L,R,s,pos)=seg
        Lsrc='app %s (%s)'%(Ls(cur_left),Lr)
        Rsrc='app %s %s'%(Ls(cur_right),Xs[xi])
        if pos==len(t):   # at a nested call
            Ldst='app %s (%s)'%(Ls(L),Lr)
            lines.append('  have c%d : steps %d ⟨%s, %s, .%s⟩ = some ⟨%s, %s, .F⟩ := rfl' % (ci,n,Lsrc,Rsrc,cur_state,Ldst,Xs[xi]))
            seq.append('c%d'%ci); ci+=1
            assert L[0]==1 and L[1]==0
            bp=L[2]; Lrest='app %s (%s)'%(Ls(L[3:]),Lr)
            lines.append('  obtain ⟨t%d, e%d⟩ := h%d %s (%s)' % (xi+1,xi+1,xi+1,B(bp),Lrest))
            seq.append('e%d'%(xi+1)); xi+=1
            cur_left=L[3:]; cur_right=R[:0]  # recomputed below
            # after return: head at pos len(t)-3, state A, right = [bp,0,0] ++ X_{xi}
            cur_right=[bp,0,0]; cur_state='A'
            # the tape cells between pos and len(t)-3 are inside cur_left? the head is at len(t)-3; right known part = [bp,0,0]
        else:
            Ldst='app %s (%s)'%(Ls(L),Lr)
            Rdst='app %s %s'%(Ls(R),Xs[xi])
            lines.append('  have c%d : steps %d ⟨%s, %s, .%s⟩ = some ⟨%s, %s, .%s⟩ := rfl' % (ci,n,Lsrc,Rsrc,cur_state,Ldst,Rdst,s))
            seq.append('c%d'%ci); ci+=1
    lines.append('  have blkL : ∀ L R : Tape, steps 11 ⟨app [false, true, true] L, app [true, false, false] R, .A⟩ =')
    lines.append('      some ⟨L, app [true, false, false] (app [false, true, false] R), .A⟩ := fun _ _ => rfl')
    lines.append('  have c%d := cross_l trans blkL (m + 1) (%s) (app %s %s)' % (ci, Lc_t, Ls(tv), Xl)); seq.append('c%d'%ci); ci+=1
    lines.append('  have c%d : steps %d ⟨%s, app [true, false, false] (rep (m + 1) [false, true, false] (app %s %s)), .A⟩ =' % (ci, nf, Lc_t, Ls(tv), Xl))
    lines.append('      some ⟨L, cons b (cons false (cons false (%s))), .A⟩ := rfl' % out_word); seq.append('c%d'%ci)
    term=seq[-1]
    for x in reversed(seq[:-1]): term='steps_seq trans %s (%s)'%(x,term)
    lines.append('  exact ⟨_, %s⟩' % term)
    return '\n'.join(lines)

if __name__=='__main__':
    fams=[('Pm','1011','010'),('PBs','1011','011000'),('Qs','1011','0110010'),('Om','111','010'),('OBs','111','011000'),('OQs','111','0110010')]
    out=['import Ports','','set_option maxRecDepth 100000','','/-! Port families of every length, generated by py/portgen.py; do not edit by hand. -/','','namespace H3919','','open TM','']
    for f in fams: out.append(family(*f)); out.append('')
    out.append('end H3919'); out.append('')
    out += ['#print axioms H3919.l_%s' % f[0] for f in fams]
    print('\n'.join(out))
