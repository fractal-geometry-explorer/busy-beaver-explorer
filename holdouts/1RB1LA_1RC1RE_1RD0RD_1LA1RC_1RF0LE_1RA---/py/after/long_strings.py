"""Writes lean/LongStrings.lean from the certificates that long_strings.lean finds.

    lean --run long_strings.lean fronts.txt > certs.txt; python3 long_strings.py certs.txt > ../../lean/LongStrings.lean
"""
import json,re,sys,textwrap
marks={};inks={};mdef=[];idef=[]
def bs(s): return f"bs {len(s)} {hex(int(s[::-1],2))}" if s else "[]"
def op(o):
    if o[0]=='g': return f".go {o[1]} {o[2]}"
    if o[0]=='l':
        k=tuple(o[2:])
        if k not in marks: marks[k]=f"ml{len(marks)}"; mdef.append(f"def {marks[k]} : Mark := ⟨{', '.join(map(bs,k))}⟩")
        return f".lev {o[1]} {marks[k]}"
    if o[2] not in inks: inks[o[2]]=f"il{len(inks)}"; idef.append(f"def {inks[o[2]]} : List Bool := {bs(o[2])}")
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
def wrap(s): return "\n".join(textwrap.wrap(s,170,subsequent_indent="    ",break_long_words=False,break_on_hyphens=False))
def ten(t): return f"⟨{bs(t[0])}, {prog(t[1])}, {t[2]}, {bs(t[3])}, {prog(t[4])}, {t[5]}⟩"
rows=[]
for l in open(sys.argv[1]):
    if ',null]' in l: continue
    x=json.loads(l)
    if x[3]: rows.append(x)
rows.sort(key=lambda x:(x[0],-x[1],x[2]))
one=[];tens=[]
for x in rows:
    c=x[9]
    if x[0]=='1': one.append(f"⟨{bs(c[0])}, {prog(c[1])}, {c[2]}, {bs(c[3])}, {bs(c[4])}, {c[5]}, {ten(c[6])}⟩")
    else: tens.append(ten(c))
G=[one[i:i+7] for i in range(0,len(one),7)]
print('''import LongString

/-!
# The strings of the old row in front of a long run: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/long_strings.py`; Lean checks every program.  `py/after/whole_row.cpp` finds which strings stand between a gap and the first long run left of it.
Each string in `longOnes` and `longTens` is such a string, and LongString.lean proves that the run behind it is not used up before the gap is full, for all blocks of 1,000 words or more.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! Markers and inert strings -/
''')
for d in mdef+idef: print(wrap(d))
print("\n/-! The certificates, the most frequent string first -/\n")
for i,g in enumerate(G): print(f"def lo{i} : List OneC := [\n"+",\n".join("  "+wrap(c).replace("\n","\n  ") for c in g)+"]\n")
print("def longTens : List TenC := [\n"+",\n".join("  "+wrap(c).replace("\n","\n  ") for c in tens)+"]\n")
for i in range(len(G)): print(f"theorem lo{i}_ok : lo{i}.all OneC.long = true := by decide +kernel")
print("theorem longTens_ok : longTens.all TenC.long = true := by decide +kernel\n")
print("def longOnes : List OneC := "+" ++ ".join(f"lo{i}" for i in range(len(G))))
print('''
theorem longOnes_ok : longOnes.all OneC.long = true := by
  simp only [longOnes, List.all_append, '''+", ".join(f"lo{i}_ok" for i in range(len(G)))+''', Bool.and_self]

/-- **%d strings in front of the run of a block of n words**: after 7 n packets, more than fit into the gap, a part of the run is still there. -/
theorem long_ones {C : OneC} (hC : C ∈ longOnes) {n : Nat} (hn : 1000 ≤ n) (Y : Tape) :
    ∃ t v f j, 7 * n ≤ t ∧ 1 ≤ j ∧ Row v f ∧
      Trips t (app C.F (rep (6 * n + 7) [true] (app [false, true, false] Y))) (f (app C.T.A (rep j tn (app (Os 6) Y)))) :=
  one_long (List.all_eq_true.mp longOnes_ok C hC) hn Y

theorem long_tens {C : TenC} (hC : C ∈ longTens) {n m : Nat} (hn : 1000 ≤ n) (hm : 3 * n ≤ m) (Y : Tape) :
    ∃ t v f j, 7 * n ≤ t ∧ 1 ≤ j ∧ Row v f ∧ Trips t (app C.F (rep m tn Y)) (f (app C.A (rep j tn Y))) :=
  ten_long (List.all_eq_true.mp longTens_ok C hC) hn hm Y

theorem long_count : longOnes.length = %d ∧ longTens.length = %d := by decide

end H60438

#print axioms H60438.long_ones
#print axioms H60438.long_tens'''%(len(one),len(one),len(tens)))
