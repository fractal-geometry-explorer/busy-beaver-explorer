"""Writes ../lean/TailRules.lean, ../lean/TailRules2.lean and ../lean/TailEnd.lean from ../data/tails.json (python3 gen_tail.py; about a minute).

TailRules.lean: for each run of tail_closure.py, the machine run from a big crossed level in front of a tape end
back to the level's left end, proved by bbtools.symtm.  Each run is stated for the shortest prefix of the tape end
it reads (the rest is any tape R).  TailEnd.lean: the 32 tape ends `tl i`, each run restated as
`enc a b (tl i) -> signal, encs Fs (tl j)`, and `tail_step`: the 32 tape ends are closed under carries.
"""
import os, sys, json, re
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "../../../tools/py"))
from bbtools.symtm import prove, rules_file, ProofError

M = "1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---"

# Post-process symtm proofs: state each repeat crossing for a variable count first (gI), then instantiate.
# Avoids Lean unifying `app [] (rep (c+9) ..)` with `rep (c+9) ..`, which takes time exponential in the offset.
import re
def word(s): return [x.strip()=='true' for x in s.strip('[]').split(',') if x.strip()]
def chain(bs, inner):
    out=inner
    for b in reversed(bs): out=f"cons {'true' if b else 'false'} ({out})"
    return out
def lw(bs): return '['+', '.join('true' if b else 'false' for b in bs)+']'
CR=re.compile(r'^  have (c\d+) : ∀ L R : Tape, steps (\d+) ⟨app (\[[^\]]*\]) L, app (\[[^\]]*\]) R, \.(\w)⟩ = some ⟨app (\[[^\]]*\]) \(app (\[[^\]]*\]) L\), R, \.(\w)⟩ := fun _ _ => rfl$')
CL=re.compile(r'^  have (c\d+) : ∀ L R : Tape, steps (\d+) ⟨app (\[[^\]]*\]) L, app (\[[^\]]*\]) R, \.(\w)⟩ = some ⟨L, app (\[[^\]]*\]) \(app (\[[^\]]*\]) R\), \.(\w)⟩ := fun _ _ => rfl$')
def fix(txt):
    L=txt.split('\n'); out=[]; info={}
    i=0
    while i<len(L):
        l=L[i]
        m=CR.match(l)
        if m:
            c,s,u,w,q,u2,v,q2=m.groups(); info[c]=('r',s,word(u),w,v,q)
        m=CL.match(l)
        if m:
            c,s,w,u,q,u2,v,q2=m.groups(); info[c]=('l',s,word(u),w,v,q)
        m2=re.match(r'^    (cross_[rl]) trans (c\d+) (.*)$', L[i+1]) if i+1<len(L) else None
        if m2 and l.endswith(':='):
            c=m2.group(2); d,s,u,w,v,q=info[c]
            g='g'+c[1:]
            if d=='r':
                ty=f"∀ (k : Nat) (L R : Tape), steps (k * {s}) ⟨{chain(u,'L')}, rep k {w} R, .{q}⟩ = some ⟨{chain(u,f'rep k {v} L')}, R, .{q}⟩"
            else:
                ty=f"∀ (k : Nat) (L R : Tape), steps (k * {s}) ⟨rep k {w} L, {chain(u,'R')}, .{q}⟩ = some ⟨L, {chain(u,f'rep k {v} R')}, .{q}⟩"
            out.append(f"  have {g} : {ty} :=")
            out.append(f"    {m2.group(1)} trans {c}")
            out.append(l)
            out.append(f"    {g} {m2.group(3)}")
            i+=2; continue
        out.append(l); i+=1
    return '\n'.join(out)


def bits(s): return ' '.join(s)
def lev(a, b): return f"(110)^{a} 1 1 (100)^{b}" if str(b) != '0' else f"(110)^{a} 1 1"
def sigs(sig, n): return 'C>' if sig == 'C' else f'B> 1 0 (100)^{n}' if sig == 'Bv' else f'B> 0 0 (100)^{n}'
def fss(Fs): return ' '.join("1 1 1 1 1 1 1 1 (100)^%s" % b if a == 'Q' else lev(a, b) for a, b in Fs)
def start(b, cspec, pre, ctx):
    a = f"(110)^c+{cspec[1] + 6}" if cspec[0] == 'sym' else f"(110)^{cspec[1] + 6}"
    return f"X A> {a} 1 1 {'1 0 0 ' if b else ''}{bits(pre)} {ctx}"
def lb(s): return '[' + ', '.join('true' if ch == '1' else 'false' for ch in s) + ']'
def nat(e):
    e = str(e)
    return f"(c + {e[2:]})" if e.startswith('c+') else e
def sigt(sig, n): return '.C' if sig == 'C' else f".{sig} {nat(n)}"
def fst(Fs): return '[' + ', '.join(f"({nat(x)}, {nat(y)})" if x != 'Q' else f"(0, 0), (0, 0), (0, 0), (0, {nat(y)})"
                                    for x, y in Fs) + ']'
def bigl(Fs):
    t = "BigL.nil"
    for a, b in reversed(Fs):
        t = f"(BigL.q (by omega) {t})" if a == 'Q' else f"(BigL.lv (by unfold BigLv; omega) {t})"
    return t
def rname(r): return f"tl{r['i']}_{r['b']}" + ('' if r['c'] == ['sym', 2] else f"_{r['c'][1]}")


def main():
    d = json.load(open(os.path.join(HERE, '../data/tails.json')))
    S, runs = d['tails'], d['runs']
    thms = []
    for r in runs:
        t, nt = S[r['i']], S[r['j']]
        for k in range(len(t) + 1):       # the shortest prefix of the tape end that the run reads
            suf = t[k:]
            if suf and not nt.endswith(suf):
                continue
            ctx = 'R' if suf else '0^inf'
            npre = nt[:len(nt) - len(suf)]
            try:
                txt, fin = prove(M, rname(r), start(r['b'], r['c'], t[:k], ctx),
                                 f"X {sigs(r['sig'], r['n'])} {fss(r['Fs'])} {bits(npre)} {ctx}",
                                 doc=f"Tape end {r['i']} behind a crossed level, run {rname(r)}.",
                                 rotate=True, count_first=True, max_seg=40, max_moves=2000000)
                break
            except ProofError:
                continue
        else:
            raise SystemExit(f"no proof for {rname(r)}")
        r['k'] = k
        thms.append(fix(txt))
        print(rname(r), k, fin.steps, file=sys.stderr)
    # two files, each under GitHub's recommended 1 MB: TailRules.lean (first half), TailRules2.lean (the rest)
    h = len(thms) // 2
    with open(os.path.join(HERE, '../lean/TailRules.lean'), 'w') as f:
        f.write(rules_file("Machine", "H112769", thms[:h], "The runs at the tape end (first half), generated by py/gen_tail.py"))
    with open(os.path.join(HERE, '../lean/TailRules2.lean'), 'w') as f:
        f.write(rules_file("TailRules", "H112769", thms[h:], "The runs at the tape end (second half), generated by py/gen_tail.py"))

    L = ["import TailRules2", "import Carry", "", "/-! The 32 tape ends and the runs that close them, generated by py/gen_tail.py.  See lean/Deep.lean. -/", "",
         "namespace H112769", "set_option linter.unusedSimpArgs false", "open TM", ""]
    for i, t in enumerate(S):
        L.append(f"def t{i} : Tape := app {lb(t)} blank")
    L.append("")
    L.append("/-- The tape ends (`blank` past 31). -/")
    L.append("def tl : Nat → Tape")
    L += [f"  | {i} => t{i}" for i in range(len(S))]
    L += ["  | _ => blank", ""]
    for r in runs:
        nm, i, j, b, cs = rname(r), r['i'], r['j'], r['b'], r['c']
        suf = S[i][r['k']:]
        a = f"(c + {cs[1] + 6})" if cs[0] == 'sym' else str(cs[1] + 6)
        sg = sigt(r['sig'], r['n'])
        L.append(f"theorem e_{nm} {'(c : Nat) ' if cs[0] == 'sym' else ''}(X : Tape) :")
        L.append(f"    ∃ k, steps k ⟨X, enc {a} {b} (tl {i}), .A⟩ = some ⟨X, Sig.tape ({sg}) (encs {fst(r['Fs'])} (tl {j})), Sig.st ({sg})⟩ := by")
        L.append(f"  have h := {nm} {'c ' if cs[0] == 'sym' else ''}X" + (f" (app {lb(suf)} blank)" if suf else ""))
        L.append(f"  simp only [tl, t{i}, t{j}, enc, encs, Sig.tape, Sig.st, W, V, app_cons, app_nil, nf_succ, nf_app3, nf_zero, nf_W, nf_V, rot, rotV] at h ⊢")
        L.append("  exact ⟨_, h⟩")
        L.append("")
    cend = sorted({r['j'] for r in runs if r['sig'] == 'C' and not r['Fs']})
    L.append("/-- The tape ends that a carry can come back into with signal `C` and no finished level. -/")
    L.append("def CEnd (j : Nat) : Prop := " + " ∨ ".join(f"j = {j}" for j in cend))
    L.append("")
    s = "\n".join(L) + "\n" + """
/-! The cut: a level is *big* if `a + b - b % 2 ≥ 8`; the word `11 11 11 11 (100)^m` (four levels `(0,0)^3 (0,m)`)
counts as one big group if `m ≥ 6`. -/

def BigLv (a b : Nat) : Prop := 8 ≤ a + b - b % 2

inductive BigL : List (Nat × Nat) → Prop
  | nil : BigL []
  | lv {a b : Nat} {L : List (Nat × Nat)} : BigLv a b → BigL L → BigL ((a, b) :: L)
  | q {m : Nat} {L : List (Nat × Nat)} : 6 ≤ m → BigL L → BigL ((0, 0) :: (0, 0) :: (0, 0) :: (0, m) :: L)

/-- The signals with the bounds that keep the finished levels big. -/
def Strong : Sig → Prop
  | .C => True
  | .Bv n => 7 ≤ n
  | .Bz n => 7 ≤ n

/-- The result of a carry that turned back at the tape end: signal, finished levels, new tape end.  It comes back
with signal `C` and no finished level only into the tape ends `CEnd`. -/
def TailRes (i : Nat) (z : Bool × Nat) : Prop :=
  ∃ (σ : Sig) (Fs : List (Nat × Nat)) (j : Nat), j < 32 ∧ Strong σ ∧ BigL Fs ∧ (Fs = [] → σ = .C → CEnd j) ∧
    ∀ X, ∃ k, steps k ⟨X, enc (zlev z).1 (zlev z).2 (tl i), .A⟩ = some ⟨X, σ.tape (encs Fs (tl j)), σ.st⟩

"""
    by_ib = {}
    for r in runs:
        by_ib.setdefault((r['i'], r['b']), []).append(r)
    def one(r, arg):
        st = "trivial" if r['sig'] == 'C' else "by simp only [Strong]; omega"
        if r['Fs']:
            ce = "fun h => absurd h (List.cons_ne_nil _ _)"
        elif r['sig'] == 'C':
            ce = "fun _ _ => by unfold CEnd; omega"
        else:
            ce = "fun _ h => Sig.noConfusion h"
        return (f"⟨{sigt(r['sig'], r['n'])}, {fst(r['Fs'])}, {r['j']}, by decide, {st}, {bigl(r['Fs'])}, {ce}, "
                f"fun X => e_{rname(r)} {arg}X⟩")
    for (i, b), ents in sorted(by_ib.items()):
        s += f"theorem ts_{i}_{b} (c : Nat) : TailRes {i} ({'true' if b else 'false'}, c + 2) := by\n"
        if len(ents) == 1:
            s += f"  exact {one(ents[0], 'c ')}\n\n"
            continue
        dd = {tuple(e['c']): e for e in ents}
        lits = sorted(v for (kind, v) in dd if kind == 'lit')
        sym = [v for (kind, v) in dd if kind == 'sym']
        assert lits == list(range(2, sym[0])), (i, b, lits, sym)
        s += "  match c with\n"
        for v in lits:
            s += f"  | {v - 2} => exact {one(dd[('lit', v)], '')}\n"
        s += f"  | c + {sym[0] - 2} => exact {one(dd[('sym', sym[0])], 'c ')}\n\n"
    s += """/-- The tape end closes: a carry that crosses the last big level `(b, c)` (`a = c + 6 ≥ 8`) into one of the 32 tape
ends comes back with a strong signal, big finished levels and again one of the 32 tape ends. -/
theorem tail_step (i : Nat) (hi : i < 32) (b : Bool) (c : Nat) (hc : 2 ≤ c) : TailRes i (b, c) := by
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
  match i, b with
"""
    assert len(S) == 32
    for i in range(32):
        for b in (0, 1):
            s += f"  | {i}, {'true' if b else 'false'} => exact ts_{i}_{b} c\n"
    s += "  | _ + 32, _ => omega\n\nend H112769\n"
    open(os.path.join(HERE, '../lean/TailEnd.lean'), 'w').write(s)


if __name__ == '__main__':
    main()
