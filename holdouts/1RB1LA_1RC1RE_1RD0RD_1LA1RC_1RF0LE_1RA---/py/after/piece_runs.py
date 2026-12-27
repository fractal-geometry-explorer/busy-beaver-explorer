"""Writes lean/PieceRuns.lean from the programs that pieces.lean finds.

    lean --run pieces.lean runs > runs.jsonl; python3 piece_runs.py runs.jsonl > ../../lean/PieceRuns.lean
"""
import json,sys,textwrap
L=[json.loads(l) for l in open(sys.argv[1])]
def bs(s):
    if not s: return "[]"
    return f"bs {len(s)} {hex(int(s[::-1],2))}"
marks={};inks={};mdef=[];idef=[]
def op(o):
    if o[0]=='g': return f".go {o[1]} {o[2]}"
    if o[0]=='l':
        k=tuple(o[2:])
        if k not in marks: marks[k]=f"mr{len(marks)}"; mdef.append(f"def {marks[k]} : Mark := ⟨{', '.join(map(bs,k))}⟩")
        return f".lev {o[1]} {marks[k]}"
    if o[2] not in inks: inks[o[2]]=f"ir{len(inks)}"; idef.append(f"def {inks[o[2]]} : List Bool := {bs(o[2])}")
    return f".ink {o[1]} {inks[o[2]]}"
def prog(p):
    parts=[];cur=[];i=0
    while i<len(p):
        j=i
        while j<len(p) and p[j]==['g',[],0]: j+=1
        if j-i>=3:
            if cur: parts.append("["+", ".join(cur)+"]"); cur=[]
            parts.append(f"gs {j-i}"); i=j
        else: cur.append(op(p[i])); i+=1
    if cur: parts.append("["+", ".join(cur)+"]")
    if not parts: return "[]"
    if len(parts)==1: return parts[0] if parts[0][0]=='[' else f"({parts[0]})"
    return "(List.flatten ["+", ".join(parts)+"])"
def lop(r):
    if r[0]=='r': return f".run {prog(r[1])} {r[2]} ({bs(r[3])}) {r[4]}"
    return f".far {r[1]} ({bs(r[2])}) {r[3]} ({bs(r[4])})"
def wrap(s): return "\n".join(textwrap.wrap(s,170,subsequent_indent="    ",break_long_words=False,break_on_hyphens=False))
progs={};pd=[];rd=[];names=[]
for x in L:
    sn,zn,bn,P,as_,s,F,j,C,l=x
    k=json.dumps(l)
    if k not in progs:
        progs[k]=f"lr{len(progs)}"; pd.append(f"def {progs[k]} : List LOp := [\n"+",\n".join("  "+wrap(lop(r)).replace("\n","\n  ") for r in l)+"]")
    nm=f"run{len(names)}"; names.append(nm)
    S=f"way{sn}.start ++ "+(f"({zn} ++ {bn})" if zn else bn)
    rd.append(wrap(f"def {nm} : Run := ({S}, ⟨{prog(P)}, .turn {as_} ({bs(s)}) ({bs(F)}) {j} ({bs(C)})⟩, {progs[k]})")+f"\ntheorem {nm}_ok : okRun {nm} = true := by decide +kernel")
N=len(names)
print(f'''import Pieces
import RightEnds

/-!
# The programs for the strings made of the machine's own pieces: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by a script (`py/after/piece_runs.py`) from the output of `planOf` and `startP`; Lean checks every program.

`runs` has the {N} strings with the start of a K (4 or 6 cells), at most one piece `x4` or `x6` of a swept digit, and one of the two ends `litP`, `litR`.  With each stands its plan up to the new stock, and the
program from the right end of that stock to one of the two slow rounds.  `runs_life`: each of the {N} strings turns the block behind it into a stock that lasts.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! Markers and inert strings -/
''')
print("\n".join(map(wrap,mdef)));print("\n".join(map(wrap,idef)))
print("\n/-! From the right end of a new stock to the rounds -/\n");print("\n".join(pd))
print("\n/-! The strings -/\n");print("\n".join(rd))
print(f'''
def runs : List Run := [{", ".join(names)}]

theorem runs_ok : ∀ x ∈ runs, okRun x = true := by
  simp only [runs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨{", ".join(n+"_ok" for n in names)}⟩

/-- All rows of n pieces. -/
def pieceRows : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (pieceRows n).flatMap fun z => [x4 ++ z, x6 ++ z]

/-- **The list is complete**: every start, every row of at most one piece, both ends. -/
theorem runs_all : ∀ s ∈ [wayK4.start, wayK6.start], ∀ b ∈ [litP, litR], ∀ n ∈ [0, 1], ∀ z ∈ pieceRows n, s ++ z ++ b ∈ runs.map (·.1) := by decide +kernel

/-- **Each of them makes a stock that lasts**: at most 7 words for every new level (`piece_life`). -/
theorem runs_life {{s z b : List Bool}} (hs : s ∈ [wayK4.start, wayK6.start]) {{n : Nat}} (hn : n ∈ [0, 1]) (hz : z ∈ pieceRows n) (hb : b ∈ [litP, litR]) :
    ∃ P : Plan, P.ok (s ++ z ++ b) = true ∧ P.endC ≠ [] ∧ ∃ (X : List Bool) (n w v c p q k : Nat), 0 < p ∧ q ≤ 7 * p ∧
      ∀ (r m : Nat) {{as : List Nat}} {{b' : Nat}} {{l l' : List It}} {{C e : List Bool}} {{L B : Tape}},
        endP P (q * r + m + n) as b' l = some (C, e, l') → Fars (c + k * r) (app e (encN l' L)) B →
        ∃ t f, 4 ^ (p * r) ≤ 256 * t + 1 ∧ Row (v + p * r) f ∧ Trips t (app (s ++ z ++ b) (encN l L)) (f (app X (rep (m + w) wL B))) := by
  obtain ⟨x, hx, e⟩ := List.mem_map.mp (runs_all s hs b hb n hn z hz)
  have ok := runs_ok x hx
  refine ⟨x.2.1, ?_, ?_, ?_⟩
  · rw [← e]; exact (Bool.and_eq_true_iff.mp ok).1
  · exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
  · rw [← e]; exact piece_life ok

end H60438

#print axioms H60438.runs_all
#print axioms H60438.runs_life''')
