"""Writes lean/ErasedRuns.lean: the strings of the old row where the first packet that reaches a long run erases it (lean/Erased.lean).

    ./whole_row items.txt 5 1 strings | grep ^string > strings.txt
    python3 erased_runs.py split strings.txt > kinds.txt
    lean --run long_strings.lean erased kinds.txt > ecerts.txt
    python3 erased_runs.py write ecerts.txt > ../../lean/ErasedRuns.lean
"""
import json,re,sys
from certs import *
def split(file):
    """gap, string before the first long run, cells behind it, 1 if a long run follows, cells behind that one, 1 if a long run follows"""
    for l in open(file):
        _,gap,s=l.split(); runs=[m.span() for m in re.finditer('1{24,}|(?:10){16,}',s)]
        big=[r for r in runs if r[1]-r[0]>=260]
        if s[big[0][0]:][:2]!='11': continue
        # a run belongs to the next digits if it is not much shorter than a quarter of the one before
        keep=[big[0]]
        for a,b in runs:
            if a>=keep[-1][1] and 6*(b-a)>=keep[-1][1]-keep[-1][0]: keep.append((a,b))
        keep=keep[:3]+[(len(s),len(s))]; end=len(keep)-1; w=[gap,s[:keep[0][0]]]
        for i in (0,1):
            if i<end: w+=[s[keep[i][1]:keep[i+1][0]] or '-',str(int(i+1<end))]
            else: w+=['-','0']
        print(*w)
def meet(v): return f"⟨{v[0]}, {v[1]}, {bs(v[2])}⟩"
def erc(c): return f"⟨{bs(c[0])}, {prog(c[1])}, {bs(c[2])}, {bs(c[3])}, {'true' if c[4][0]=='1' else 'false'}, {bs(c[4][1:])}, {bs(c[5])}, {meet(c[6])}, {meet(c[7])}⟩"
def ten(t): return f"⟨{bs(t[0])}, {prog(t[1])}, {t[2]}, {bs(t[3])}, {prog(t[4])}, {t[5]}⟩"
def one(c): return f"⟨{bs(c[0])}, {prog(c[1])}, {c[2]}, {bs(c[3])}, {bs(c[4])}, {c[5]}, {ten(c[6])}⟩"
def write(file):
    lists={'erasedNext':{},'erasedOne':{},'erasedTwo':{}}
    for l in open(file):
        if ',null]' in l: continue
        x=json.loads(l); name='erasedTwo' if x[1]==2 else 'erasedNext' if x[2] else 'erasedOne'
        t=f"⟨{erc(x[3])},\n{one(x[4])}⟩" if x[2] else erc(x[3])
        lists[name].setdefault(t,[]).append(x[0])
    print('''import Erased

/-!
# The strings of the old row whose long run is erased by one packet: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  `py/after/whole_row.cpp` finds which strings stand between a gap and the first long run left of it,
and which cells stand behind this run.  The theorems of Erased.lean hold for all of them, for every length of the runs.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! Markers and inert strings -/
''')
    for d in mdef+idef: print(wrap(d.replace("def ml","def mx",1).replace("def il","def ix",1)))
    ty={'erasedNext':'ErN','erasedOne':'ErC','erasedTwo':'ErC'}
    say={'erasedNext':'One run is erased, and the next run lasts.','erasedOne':'One run is erased.','erasedTwo':'Two runs are erased, with a digit between them.'}
    fix=lambda t:re.sub(r"\bil(\d+)\b",r"ix\1",re.sub(r"\bml(\d+)\b",r"mx\1",t))
    for n,d in lists.items():
        print(f"\n/-- {say[n]}  Gaps: {', '.join(str(g) for v in d.values() for g in v)}. -/")
        print(f"def {n} : List {ty[n]} := [\n"+",\n".join("  "+"\n".join(wrap(p) for p in fix(t).split("\n")).replace("\n","\n  ") for t in d)+"]")
    plain=lambda c:"("+", ".join("true" if v[1]==0 and all(a==1 for a in v[0]) else "false" for v in c[6:8])+")"
    par={'erasedNext':[],'erasedOne':[],'erasedTwo':[]}
    seen=set()
    for l in open(file):
        if ',null]' in l: continue
        x=json.loads(l); t=json.dumps(x[3:]); n='erasedTwo' if x[1]==2 else 'erasedNext' if x[2] else 'erasedOne'
        if (n,t) not in seen: seen.add((n,t)); par[n].append(plain(x[3]))
    print('''
/-! `next_plain`, `one_plain`, `two_plain`: does the end take one word for each packet, for even and for odd n -/

theorem erasedNext_ok : erasedNext.all ErN.ok = true := by decide +kernel
theorem next_plain : (erasedNext.map fun C => (C.E.v0.plain, C.E.v1.plain)) = [PLN] := by decide +kernel
theorem one_plain : (erasedOne.map fun C => (C.v0.plain, C.v1.plain)) = [PLO] := by decide +kernel
theorem two_plain : (erasedTwo.map fun C => (C.v0.plain, C.v1.plain)) = [PLT] := by decide +kernel
theorem erasedOne_ok : erasedOne.all ErC.ok = true := by decide +kernel
theorem erasedTwo_ok : erasedTwo.all ErC.ok = true := by decide +kernel

/-- `erase_next` for each string of the first list: the packet comes back over F, and a part of the next run is left. -/
theorem erased_next {C : ErN} (hC : C ∈ erasedNext) {n m : Nat} (hp : (C.E.meet n).plain = true) (hn : 5 ≤ n) (hm : 1000 ≤ m) (hnm : n ≤ 4 * m + 600) (Y : Tape) :
    ∃ f Z g v u j, Row (levs C.E.p) f ∧
      Trips (cost C.E.p + 4 ^ levs C.E.p) (app C.E.F (rep (6 * n + 7) [true] (app (C.E.c :: C.E.G) (rep (6 * m + 7) [true] (app [false, true, false] Y)))))
        (f (app (C.E.meet n).F Z)) ∧
      1 ≤ j ∧ Row v g ∧ 7 * m ≤ fill n + 8 + u ∧ Trips u Z (g (app C.N.T.A (rep j tn (app (Os 6) Y)))) :=
  erase_next (List.all_eq_true.mp erasedNext_ok C hC) hp hn hm hnm Y

/-- `erase_life` for the second list. -/
theorem erased_one {C : ErC} (hC : C ∈ erasedOne) {n : Nat} (hn : 5 ≤ n) {Y Z1 Z : Tape} (hy : Trips (fill n) (app C.X Y) Z1) (hr : Resp (C.meet n).as (C.meet n).b Z1 Z) :
    ∃ f, Row (levs C.p) f ∧ Trips (cost C.p + 4 ^ levs C.p) (app C.F (rep (6 * n + 7) [true] (app (C.c :: C.G) Y))) (f (app (C.meet n).F Z)) :=
  erase_life (List.all_eq_true.mp erasedOne_ok C hC) hn hy hr

/-- `erase_two` for the third list. -/
theorem erased_two {C : ErC} (hC : C ∈ erasedTwo) {n m : Nat} (hp : (C.meet n).plain = true) (hn : 7 ≤ n) (hm : 4 ≤ m) {Y Z : Tape} (hy : Trips (fill2 n m + (C.meet n).as.length) (app C.X Y) Z) :
    ∃ f, Row (levs C.p) f ∧ Trips (cost C.p + 4 ^ levs C.p) (app C.F (rep (6 * n + 7) [true] (app sepT (rep (6 * m + 7) [true] (app (C.c :: C.G) Y)))))
      (f (app (C.meet n).F (app (digitOf m).2.2.1 Z))) := by
  simp only [Meet.plain, Bool.and_eq_true, beq_iff_eq] at hp
  exact erase_two (List.all_eq_true.mp erasedTwo_ok C hC) hn hm hp.1.1 hp.1.2 hy
'''.replace('PLN',', '.join(par['erasedNext'])).replace('PLO',', '.join(par['erasedOne'])).replace('PLT',', '.join(par['erasedTwo'])))
    print("-- "+", ".join(f"{n}: {len(d)} strings, {sum(map(len,d.values()))} gaps" for n,d in lists.items())+"\n\nend H60438\n\n#print axioms H60438.erased_next\n#print axioms H60438.erased_one\n#print axioms H60438.erased_two")
{'split':split,'write':write}[sys.argv[1]](sys.argv[2])
