"""Write lean/Endc.lean: the 3-word end counter of 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC in Lean, 7 December 2026.

Simulates each E-send on `0^a X (1001)^m 1000` with the row symbolic (a row trip when F reaches the row, a row
word borrowed when another state reaches it) and prints each send as a chain of `rfl` segments and `trip`s.

  python3 py/endc_lean.py        # rewrites lean/Endc.lean
"""
import os, sys
T={'A':[(1,1,'B'),(1,1,'F')],'B':[(1,-1,'C'),(0,-1,'B')],'C':[(1,1,'E'),(1,-1,'D')],
   'D':[(1,1,'E'),(0,-1,'B')],'E':[(1,1,'A'),(0,1,'E')],'F':[None,(0,1,'C')]}
import sys
ZW='0110'; ROW='1001'
def L(bits): return '[' + ', '.join('true' if b in (1,'1') else 'false' for b in bits) + ']'
def send(X, c):
    """Simulate one E-send on app X (Rt (n+c)). Returns (segments, z, X2, cout, q) or raises if c too small.
    segments: list of (start_cfg_lean, k, end_cfg_lean, kind) ; kind 'trip' after segment if ended at F boundary."""
    t=[int(ch) for ch in X]; h=0; st='E'; s=0; cur=c
    start='⟨L, app %s (Rt (n + %d)), .E⟩' % (L(X), c)
    segs=[]
    while h>=0:
        if h==len(t):
            if st=='F':
                Y=list(reversed(t))
                segs.append((start, s, '⟨app %s L, Rt (n + %d), .F⟩' % (L(Y), cur), cur, L(Y)))
                start='onL (app %s L) (Rt (n + %d + 1)) .C' % (L(Y), cur)
                cur+=1; st='C'; h=len(t)-1; s=0; continue
            if cur==0: raise ValueError('need')
            t+= [int(ch) for ch in ROW]; cur-=1
        o=T[st][t[h]]
        if o is None: raise Exception('HALT')
        t[h],d,st=o[0],o[1],o[2]; h+=d; s+=1
    assert st in 'BD', st
    Xo=''.join(map(str,t)); z=0; tr=0
    while Xo.startswith(ZW): Xo=Xo[4:]; z+=1
    while Xo.endswith(ROW): Xo=Xo[:-4]; tr+=1
    cout=cur+tr
    end='onL L (rep %d zw (app %s (Rt (n + %d)))) .%s' % (z, L(Xo), cout, st)
    segs.append((start, s, end, None, None))
    return segs, z, Xo, cout, st
def send_lemma(name, X, c):
    segs, z, Xo, cout, q = send(X, c)
    out=['theorem %s (n : Nat) : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧' % name,
         '    steps k ⟨L, app %s (Rt (n + %d)), .E⟩ = some (onL L (rep %d zw (app %s (Rt (n + %d)))) q) := by' % (L(X), c, z, L(Xo), cout),
         '  intro L']
    chain=[]
    for i,(st_,k,en,cur,Y) in enumerate(segs):
        out.append('  have h%d : steps %d (%s) = some (%s) := rfl' % (i, k, st_, en))
        chain.append('h%d' % i)
        if cur is not None:
            out.append('  obtain ⟨t%d, g%d⟩ := trip (n + %d) (app %s L)' % (i, i, cur, Y))
            chain.append('g%d' % i)
    expr=chain[-1]
    for hname in reversed(chain[:-1]):
        expr='steps_seq trans %s (%s)' % (hname, expr)
    out.append('  exact ⟨_, .%s, %s, %s⟩' % (q, 'Or.inl rfl' if q=='B' else 'Or.inr rfl', expr))
    return '\n'.join(out), z, Xo, cout
def chain(prefix, X, stop, maxsends=200):
    """Find minimal C0 so that the whole chain from X works; return list of (X, c) and final."""
    for C0 in range(0, 40):
        try:
            seq=[]; x=X; c=C0; Z=0
            for i in range(maxsends):
                segs,z,xo,co,q=send(x,c); seq.append((x,c)); Z+=z; x=xo; c=co
                if x in stop and i>=0: return C0, seq, x, c, Z
            raise Exception('no stop')
        except ValueError:
            continue
    raise Exception('C0')
s0='110001000101'
cyc=[s0]; x=s0
while True:
    segs,z,x,co,q=send(x,0); assert z==0
    if x==s0: break
    cyc.append(x)
which='all'
out=[]
out.append('/-! ### The nine phases of the 3-word end counter -/\n')
for i,c in enumerate(cyc):
    out.append('/-- Phase %d of the 3-word counter. -/\ndef ph%d : List Bool := %s\n' % (i,i,L(c)))
# cycle sends
for i,c in enumerate(cyc):
    txt,z,xo,co=send_lemma('cyc%d' % i, c, 0)
    assert z==0 and xo==cyc[(i+1)%9]
    out.append(txt+'\n')
def chainthm(name, X, C0, seq, f, cf, Z, doc):
    lines=[]
    for j,(x,c) in enumerate(seq):
        txt,z,xo,co=send_lemma('%s_s%d' % (name,j), x, c)
        lines.append(txt+'\n')
    j=cyc.index(f)
    st=['/-- %s -/' % doc,
        'theorem %s (a n : Nat) : ESends (rep a zw (app %s (Rt (n + %d)))) (rep (a + %d) zw (app ph%d (Rt (n + %d)))) := by' % (name, L(X), C0, Z, j, cf)]
    acc='a'
    for jj,(x,c) in enumerate(seq):
        st.append('  refine .step (lift (%s_s%d n) %s) ?_' % (name, jj, acc))
        z=send(x,c)[1]
        acc='(%s + %d)' % (acc, z)
    st.append('  rw [show %s = a + %d by omega]; exact .refl _' % (acc, Z))
    return '\n'.join(lines)+'\n'+'\n'.join(st)+'\n'
for i,c in enumerate(cyc):
    if which!='all' and str(i)!=which: continue
    X='11100010'+c
    C0,seq,f,cf,Z=chain('',X,set(cyc))
    out.append(chainthm('arr%d' % i, X, C0, seq, f, cf, Z,
        'A `2 1` arriving at phase %d: %d E-sends later the counter is at phase %d, with 3 words, and the pair has become two zero words.' % (i, len(seq), cyc.index(f))))
BODY='\n'.join(out)
if which=='all':
    t=[]
    t.append('/-- The phases by number (8 for any larger number). -/')
    t.append('def ph : Nat → List Bool\n' + '\n'.join('  | %d => ph%d' % (i,i) for i in range(8)) + '\n  | _ => ph8\n')
    # phase step
    t.append('/-- **The counter steps through its 9 phases**: each E-send moves it to the next phase and never shortens the row\n(the sends from phases 2 and 6 cross the row and lengthen it by one word). -/')
    t.append('theorem phase_step (i a m : Nat) (hi : i < 9) : ∃ m\', m ≤ m\' ∧\n    ESend (rep a zw (app (ph i) (Rt m))) (rep a zw (app (ph ((i + 1) % 9)) (Rt m\'))) := by')
    t.append('  rcases (by omega : ' + ' ∨ '.join('i = %d' % i for i in range(9)) + ') with ' + ' | '.join(['rfl']*9))
    for i,c in enumerate(cyc):
        co=send(c,0)[3]
        t.append('  · exact ⟨m + %d, by omega, lift (cyc%d m) a⟩' % (co, i))
    t.append('')
    t.append('/-- Nine E-sends: back to phase 0 with two more row words. -/')
    t.append('theorem counter_cycle (a m : Nat) : ESends (rep a zw (app ph0 (Rt m))) (rep a zw (app ph0 (Rt (m + 2)))) :=')
    m='m'; parts=[]
    for i,c in enumerate(cyc):
        co=send(c,0)[3]
        parts.append('.step (lift (cyc%d %s) a)' % (i, m))
        if co: m='(%s + 1)' % m if m=='m' else '(m + 2)'
    t.append('  ' + ' <| '.join(parts) + ' <| .refl _\n')
    C=[]
    for i,c in enumerate(cyc):
        C0,seq,f,cf,Z=chain('','11100010'+c,set(cyc)); C.append((C0,cyc.index(f),cf,Z))
    mx=max(x[0] for x in C)
    t.append('/-- **The 9 arrival cases**: a `2 1` that reaches the counter (no zero words between them), at any phase and with\nat least %d row words, turns into two zero words, and the counter is again at one of its 9 phases (3 or 7), with\nas many row words or more. -/' % mx)
    t.append('theorem arrival (i a m : Nat) (hi : i < 9) (hm : %d ≤ m) : ∃ j m\', j < 9 ∧ m ≤ m\' ∧\n    ESends (P a 0 (app (ph i) (Rt m))) (rep (a + 2) zw (app (ph j) (Rt m\'))) := by' % mx)
    t.append('  rcases (by omega : ' + ' ∨ '.join('i = %d' % i for i in range(9)) + ') with ' + ' | '.join(['rfl']*9))
    for i,(C0,j,cf,Z) in enumerate(C):
        assert Z==2
        if C0==0:
            t.append('  · exact ⟨%d, m + %d, by decide, by omega, arr%d a m⟩' % (j, cf, i))
        else:
            t.append('  · obtain ⟨n, rfl⟩ : ∃ n, m = n + %d := ⟨m - %d, by omega⟩' % (C0,C0))
            t.append('    exact ⟨%d, n + %d, by decide, by omega, arr%d a n⟩' % (j, cf, i))
    BODY+='\n'+'\n'.join(t)

TEMPLATE = "import Cleanup\n\n/-!\n# The end counter of 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC (3 words), in Lean\n\nGenerated by `py/endc_lean.py`; do not edit by hand.\n\nFrom width 317 on the far end of the block is a 3-word counter (words over `1100 1101 0100 0101`), then the row\n`(1001)^m`, then `1000` and blank tape (`Rt m`).  Only E-sends reach it, after any number of zero digits.\n\n* `trip`: F entering the row crosses it, adds one row word at the far end, and comes back in C (for every m).\n* `cyc0`..`cyc8`, **`phase_step`**, **`counter_cycle`**: the counter goes through 9 phases `ph0`..`ph8`, one per\n  E-send; the sends from phases 2 and 6 make a row trip, so 9 sends add 2 row words.\n* `arr<i>` and **`arrival`**: a travelling `2 1` that reaches the counter at any phase becomes two zero digits within\n  20 to 29 E-sends, and the counter is again at a phase (3 or 7) with 3 words (needs at least 5 row words; some of\n  these sends borrow row words and give them back).\n\nEvery send comes back to the zero digits in B or D (`lift`, with `ezeros`/`zback` of `Block.lean`).  Each send is a\nchain of `rfl` segments (symbolic in the left tape and the row length) and row trips.  Kernel only.\n-/\n\nset_option maxRecDepth 100000\n\nnamespace H154101\n\nopen TM\n\n/-- A row word. -/\ndef row : List Bool := [true, false, false, true]\n\n/-- The far end of the block: the row `(1001)^m`, then `1000`, then blank tape (written `1` and blank). -/\ndef Rt (m : Nat) : Tape := rep m row (app [true] blank)\n\ntheorem Rt_succ (m : Nat) : Rt (m + 1) = app row (Rt m) := rfl\n\n/-- **The row trip**: F entering the row crosses it, lengthens it by one word, and comes back in C. -/\ntheorem trip (m : Nat) (L : Tape) : ∃ k, steps k ⟨L, Rt m, .F⟩ = some (onL L (Rt (m + 1)) .C) := by\n  have c1 : ∀ L R : Tape, steps 4 ⟨app [] L, app row R, .F⟩ =\n      some ⟨app [] (app [true, true, true, false] L), R, .F⟩ := fun _ _ => rfl\n  have h1 := cross_r trans c1 m L (app [true] blank)\n  have h2 : steps 9 ⟨rep m [true, true, true, false] L, app [true] blank, .F⟩ =\n      some (lcfg (rep m [true, true, true, false] L) (app [] (Rt 1)) .C) := rfl\n  have c3 : ∀ L R : Tape, steps 4 (lcfg (app [true, true, true, false] L) (app [] R) .C) =\n      some (lcfg L (app [] (app row R)) .C) := fun _ _ => rfl\n  have h3 := cross_ml trans c3 m L (Rt 1)\n  have e : rep m row (Rt 1) = Rt (m + 1) := by\n    simp only [Rt]; exact rep_app_comm m row _\n  simp only [app_nil] at h1 h2 h3\n  rw [e] at h3\n  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩\n\n/-- A send on the last words of the block, lifted over any number of zero digits in front. -/\ntheorem lift {X : List Bool} {R T : Tape} {z : Nat}\n    (h : ∀ L : Tape, ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, app X R, .E⟩ = some (onL L (rep z zw T) q))\n    (a : Nat) : ESend (rep a zw (app X R)) (rep (a + z) zw T) := by\n  intro L\n  obtain ⟨k, q, hq, h1⟩ := h (rep a [true, false, true, true] L)\n  obtain ⟨q', hq', h2⟩ := zback a L (rep z zw T) q hq\n  refine ⟨a * 4 + (k + a * 4), q', hq', ?_⟩\n  rw [rep_add]\n  exact steps_seq trans (ezeros a L (app X R)) (steps_seq trans h1 h2)\n\n%%BODY%%"
if __name__ == '__main__':
  here = os.path.dirname(os.path.abspath(__file__))
  open(os.path.join(here, '..', 'lean', 'Endc.lean'), 'w').write(TEMPLATE.replace('%%BODY%%', BODY + '\n\nend H154101\n'))
  print('wrote lean/Endc.lean')
