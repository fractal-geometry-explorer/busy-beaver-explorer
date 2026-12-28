"""Writes lean/ErasedRuns.lean: the strings of the old row where the first packet that reaches a long run erases it (lean/Erased.lean).

    ./whole_row items.txt 5 1 strings | grep ^string > strings.txt
    python3 erased_runs.py split strings.txt > kinds.txt
    lean --run long_strings.lean erased kinds.txt > ecerts.txt
    python3 erased_runs.py write ecerts.txt > ../../lean/ErasedRuns.lean
    lean --run long_strings.lean grown kinds.txt > gcerts.txt
    python3 erased_runs.py grown gcerts.txt > ../../lean/GrownRuns.lean      -- the strings of lean/Grown.lean
    ./whole_row items.txt 5 1 strings 8 | grep ^string > strings8.txt      -- the blocks further back are long too, so every run of the real row is seen
    python3 erased_runs.py segs strings8.txt > segs.txt
    lean --run long_strings.lean more segs.txt > mcerts.txt                       -- about 15 minutes
    python3 erased_runs.py more mcerts.txt       -- the strings of lean/GrownMore.lean: writes lean/GrownMoreDefs.lean, GrownMore1.lean ... GrownMoreRuns.lean
    python3 erased_runs.py last mcerts.txt       -- the cases of lean/GrownTwice.lean: writes lean/GrownTwiceDefs.lean, GrownTwice1.lean ... GrownTwiceRuns.lean
    python3 erased_runs.py between mcerts.txt    -- the gaps with a string between two erased runs: writes lean/GrownBetweenDefs.lean ... GrownBetweenRuns.lean
    python3 erased_runs.py segs strings8.txt FIRST > segs1.txt ; lean --run long_strings.lean more segs1.txt > fcerts.txt ; cat segs.txt segs1.txt > all.txt
    python3 erased_runs.py first fcerts.txt      -- five strings of lean/GrownRuns.lean again: writes lean/GrownFirstDefs.lean ... GrownFirstRuns.lean
    python3 erased_runs.py below all.txt mcerts.txt fcerts.txt > below.txt ; lean --run long_strings.lean below below.txt > plans.txt
    python3 erased_runs.py answers plans.txt all.txt mcerts.txt fcerts.txt      -- the row further back answers: writes lean/GrownAnswers.lean
    python3 erased_runs.py seeds plans.txt all.txt mcerts.txt fcerts.txt > seeds.txt ; lean --run hand_levels.lean seeds.txt 0 1 > nodes.txt    -- about 5 minutes
    python3 gap_tape.py > gap_tape.txt ; lean --run hand_levels.lean tape gap_tape.txt 11 > cells.txt ; python3 erased_runs.py row cells.txt    -- about 5 minutes
    python3 erased_runs.py hands nodes.txt      -- the levels of lean/GrownLevels.lean: writes lean/GrownNodesDefs.lean, GrownNodes1.lean ... GrownNodes.lean
    python3 gap_tape.py erased > erased.txt ; lean --run hand_levels.lean tape erased.txt 11 > cells.txt ; python3 erased_runs.py string erased.txt > string.txt ; lean --run long_strings.lean more string.txt > cert.txt
    python3 erased_runs.py seed string.txt cert.txt > seed.txt ; lean --run hand_levels.lean seed.txt 0 1 > new.txt ; python3 erased_runs.py erased cells.txt string.txt cert.txt new.txt nodes.txt    -- writes lean/GrownErasedCells.lean
    python3 gap_tape.py used > used.txt ; python3 erased_runs.py used_one used.txt > one.txt ; lean --run long_strings.lean one.txt > cert.txt
    python3 erased_runs.py used_ask used.txt cert.txt > ask.txt ; lean --run hand_levels.lean tape ask.txt 5 > cells.txt ; python3 erased_runs.py used used.txt cert.txt cells.txt    -- writes lean/GrownUsedCells.lean
    python3 erased_runs.py levels all.txt mcerts.txt fcerts.txt > levels.txt    -- for crossings.cpp
"""
import json,os,re,sys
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
def one_run(c): return f"⟨{bs(c[0])}, {prog(c[1])}, {c[2]}, {bs(c[3])}, {bs(c[4])}, {c[5]}, {ten(c[6])}⟩"
def write(file):
    lists={'erasedNext':{},'erasedOne':{},'erasedTwo':{}}
    for l in open(file):
        if ',null]' in l: continue
        x=json.loads(l); name='erasedTwo' if x[1]==2 else 'erasedNext' if x[2] else 'erasedOne'
        t=f"⟨{erc(x[3])},\n{one_run(x[4])}⟩" if x[2] else erc(x[3])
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
def lop(r):
    if r[0]=='r': return f".run {prog(r[1])} {r[2]} ({bs(r[3])}) {r[4]}"
    return f".far {r[1]} ({bs(r[2])}) {r[3]} ({bs(r[4])})"
def turn(v): return f"⟨{v[0]}, {v[1]}, {bs(v[2])}, {prog(v[3])}, {v[4]}, {bs(v[5])}, {bs(v[6])}, {v[7]}, {bs(v[8])}⟩"
def grown(file):
    progs={};defs=[];kinds=[]
    for l in open(file):
        if ',null]' in l: continue
        x=json.loads(l); n=len(kinds); ps=[]
        for v in x[11:13]:
            t=json.dumps(v[9])
            if t not in progs:
                progs[t]=f"lg{len(progs)}"; defs.append(f"def {progs[t]} : List LOp := [\n"+",\n".join("  "+wrap(lop(r)).replace("\n","\n  ") for r in v[9])+"]")
            ps.append(progs[t])
        c=f"⟨{bs(x[1])}, {prog(x[2])}, {bs(x[3])}, {bs(x[4])}, {'true' if x[5][0]=='1' else 'false'}, {bs(x[5][1:])}, {bs(x[6])}, {prog(x[7])}, {x[8]}, ⟨{', '.join(map(bs,x[9]))}⟩, {bs(x[10])},\n{turn(x[11])},\n{turn(x[12])}⟩"
        c="\n".join("  "+wrap(p).replace("\n","\n  ") for p in c.split("\n"))
        t=f"/-- Gap {x[0]}. -/\ndef grow{n} : GrowC :=\n{c}\n"
        t+=f"theorem grow{n}_ok : (grow{n}.ok && grow{n}.fine) = true := by decide +kernel\n"
        t+=f"theorem grow{n}_slow : (slowP {ps[0]} grow{n}.v0.C && slowP {ps[1]} grow{n}.v1.C) = true := by decide +kernel\n"
        if x[13]: t+=wrap(f"def next{n} : OneC := {one_run(x[13])}")+f"\ntheorem next{n}_ok : nextOk grow{n} next{n} = true := by decide +kernel\n"
        kinds.append((t,ps,x[0],bool(x[13])))
    fix=lambda t:re.sub(r"\bil(\d+)\b",r"ig\1",re.sub(r"\bml(\d+)\b",r"mg\1",t))
    N=range(len(kinds))
    print('''import Grown

/-!
# The strings of the old row whose erased run becomes a new stock: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from Grown.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-- The bounds of `new_stock` hold from n = 3000 on, and the last window of the conversion is one of the three kinds of `window`. -/
def GrowC.fine (C : GrowC) : Bool := decide (C.need C.v0 ≤ 4000 ∧ C.need C.v1 ≤ 4000) && [(2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 2)].all (fun x => winOk C.M x.1 x.2)

/-! Markers and inert strings -/
''')
    for d in mdef+idef: print(wrap(fix(d)))
    print("\n/-! From the right end of a new stock to the slow rounds -/\n")
    for d in defs: print(fix(d))
    print("\n/-! The strings -/\n")
    for k in kinds: print(fix(k[0]))
    print(f"/-- The strings, each with the programs of its two new stocks. -/")
    print(wrap("def grownList : List (GrowC × List LOp × List LOp) := ["+", ".join(f"(grow{i}, {kinds[i][1][0]}, {kinds[i][1][1]})" for i in N)+"]"))
    print("/-- The strings with a certificate for the next run. -/")
    print("def grownNext : List (GrowC × OneC) := ["+", ".join(f"(grow{i}, next{i})" for i in N if kinds[i][3])+"]")
    print(f'''
theorem grown_ok : ∀ x ∈ grownList, (x.1.ok && x.1.fine) = true ∧ (slowP x.2.1 x.1.v0.C && slowP x.2.2 x.1.v1.C) = true := by
  simp only [grownList, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨{", ".join(f"⟨grow{i}_ok, grow{i}_slow⟩" for i in N)}⟩

theorem grownNext_ok : ∀ x ∈ grownNext, nextOk x.1 x.2 = true := by
  simp only [grownNext, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨{", ".join(f"next{i}_ok" for i in N if kinds[i][3])}⟩

/-- **The run of a block of n words, n ≥ 3000, becomes a stock of n / 2 - 1400 words or more, and this stock lasts.**  N: the packets that the tape behind the first level answers, about n / 2.
as, b: what the last window of the conversion asks for (`window`). -/
theorem grown_stock {{x : GrowC × List LOp × List LOp}} (hx : x ∈ grownList) {{n N : Nat}} (hn : 3000 ≤ n)
    (hN : 4 * fill n + 3 * (2 * x.1.k) + 12 * (x.1.turn n).sent ≤ 12 * N) {{Y Z : Tape}} (hY : Trips N (app x.1.S1 Y) Z) :
    ∃ m k i X' N' as b e, n ≤ 2 * m + 2800 ∧ Trips N' X' Z ∧ runS b as (U k ++ x.1.M.dig i) Z12 .D = some e ∧ ((as = [] ∧ b = 0) ∨ (as = [1] ∧ b = 0) ∨ (as = [2] ∧ b = 2)) ∧
      ∃ (X : List Bool) (n0 w c p q g : Nat), 0 < p ∧ q ≤ 7 * p ∧ ∀ {{Y' B : Tape}}, Resp as b X' Y' → ∀ r m', q * r + m' + n0 = m → Fars (c + g * r) (app e Y') B →
        ∃ t f v, 4 ^ (p * r) ≤ 256 * t + 1 ∧ p * r ≤ v ∧ Row v f ∧
          Trips (x.1.packets n + t) (app x.1.F (rep (6 * n + 7) [true] (app (x.1.c :: x.1.G) Y))) (f (app X (rep (m' + w) wL B))) := by
  obtain ⟨h1, h2⟩ := grown_ok x hx
  simp only [Bool.and_eq_true, GrowC.fine, decide_eq_true_eq] at h1 h2
  obtain ⟨h1, ⟨h3, h4⟩, h5⟩ := h1
  have a : x.1.need (x.1.turn n) ≤ 4000 := by unfold GrowC.turn; split <;> assumption
  have b : ∃ l, slowP l (x.1.turn n).C = true := by
    unfold GrowC.turn; split
    · exact ⟨_, h2.1⟩
    · exact ⟨_, h2.2⟩
  obtain ⟨l, b⟩ := b
  have f : 6 * n ≤ 4 * fill n + 29 := by unfold fill; omega
  obtain ⟨m, k, i, X', N', c1, c2, c3, c4, c5, X, n0, w, c, p, q, g, d1, d2, H⟩ := grown_lasts h1 b (by omega) (by omega) hN hY
  obtain ⟨as, b, e, e1, e2⟩ := window h5 c2 c3 c4
  exact ⟨m, k, i, X', N', as, b, e, by omega, c5, e1, e2, X, n0, w, c, p, q, g, d1, d2, fun e3 => H e1 e3⟩

end H60438

#print axioms H60438.grown_stock
#print axioms H60438.grownNext_ok''')
    print("-- gaps: "+", ".join(str(k[2]) for k in kinds))
GAPS="23 31 41 74 206 233 261 312 359 382 405 498 623 745 757 800 818 965 967 1210 1225 1229 1324".split()
def segs(file,which=''):
    """gap, and the cells between the runs of ones (140 cells or more).  A long run of words 10 is cut after 600 words, and so is everything behind it."""
    for l in open(file):
        _,gap,s=l.split(); m=re.search('(10){700,}',s)
        if m: s=s[:m.start()+1200]
        if (int(gap) in FIRST if which else gap in GAPS): print(gap,*re.split('1{140,}',s))
BETWEEN=(31,800,1210)
FIRST=(341,363,576,728,1243)
def simple(x):
    """Is this case in lean/GrownMoreRuns.lean?  The others are in lean/GrownTwiceRuns.lean."""
    return len(x[10])!=4 and x[0] not in (623,965,967)+BETWEEN and (x[0]!=233 or not x[1][1]) and (x[0]!=818 or x[1][1])
def mk(m): return f"⟨{', '.join(map(bs,m))}⟩"
def boo(b): return 'true' if b else 'false'
def tail(t):
    if t[0]=='calm': return '.calm'
    if t[0]=='over': return f"(.over {t[1]} ({bs(t[2])}) ({bs(t[3])}) {t[4]} ({bs(t[5])}) {lops(t[6])} ({bs(t[7])}) {t[8]} {prog(t[9])} {t[10]} {mk(t[11])} ({bs(t[12])}))"
    if t[0]=='lev': return f"(.lev {t[1]} {mk(t[2])} ({bs(t[3])}))"
    return f"(.conv {t[1]} ({bs(t[2])}) ({bs(t[3])}) {t[4]} ({bs(t[5])}) {t[6]} {prog(t[7])} {t[8]} {mk(t[9])} ({bs(t[10])}))"
def close(e): return f"⟨{e[0]}, {e[1]}, {bs(e[2])}, {prog(e[3])}, {tail(e[4])}⟩"
trees={}
def tree(x):
    """The name of a certificate of type B; the parts are written first."""
    w=lambda t:f"({bs(t)})"
    if x[0]=='lev': t=f".lev {boo(x[1])} {w(x[2])} {w(x[3])} {x[4]} {prog(x[5])} {x[6]} {mk(x[7])} {w(x[8])}"
    elif x[0]=='ask': t=f".ask {boo(x[1])} {w(x[2])} {x[3]} {x[4]} {w(x[5])} {x[6]} {prog(x[7])} {x[8]} {mk(x[9])} {w(x[10])}"
    elif x[0]=='hit': t=f".hit {boo(x[1])} {w(x[2])} {w(x[3])} {x[4]} {prog(x[5])} {w(x[6])} {w(x[7])} {x[8]} {x[9]} {w(x[10])} {prog(x[11])} {x[12]} {mk(x[13])} {w(x[14])}"
    elif x[0]=='run': t=f".run {boo(x[1])} {w(x[2])} {w(x[3])} {x[4]} {prog(x[5])} {w(x[6])} {w(x[7])} {boo(x[8])} {tree(x[9])}\n{close(x[10])}"
    else: t=f".sep {boo(x[1])} {w(x[2])} {x[3]} {x[4]} {w(x[5])} {boo(x[6])} {tree(x[7])}\n{close(x[8])}"
    if t not in trees: trees[t]=f"bt{len(trees)}"
    return trees[t]
def lops(l): return "["+", ".join(map(lop,l))+"]"
def kind(k):
    if k[0]==1: return f".slow {lops(k[1])}"
    if k[0]==3: return f".third ⟨{', '.join(map(bs,k[3:6]))}⟩ {lops(k[1])} {k[2]}"
    return f".fast {lops(k[1])} {lops(k[2])} ({bs(k[3])}) {k[4]} {k[5]} {k[6]}"
def more(file,parts=14,names=None):
    """GrownMoreDefs.lean (markers, trees, strings), GrownMore1.lean ... (the checks, in parts that can run at the same time), GrownMoreRuns.lean (all together)"""
    lean=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../lean/')
    files={}; cur=[None]
    def print(t): files[cur[0]].append(t)
    def start(name,imports,title):
        cur[0]=name; files[name]=["\n".join("import "+i for i in imports)+f'''

/-!
# {title}: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000
''']
    items={}; kn={}; heads={}
    for l in open(file):
        if l[0]!='[' or ',null]' in l: continue
        x=json.loads(l); assert x[2] and x[3] and x[11][0],x[:5]
        if not simple(x): continue
        h=(bs(x[5]),prog(x[6]),bs(x[7]),bs(x[8])); heads.setdefault(h,f"hd{len(heads)}")
        k=kind(x[11]); kn.setdefault(k,f"kd{len(kn)}")
        items.setdefault((heads[h],boo(x[1][0]),tree(x[9]),turn(x[10]),kn[k]),[]).append((x[0],x[1]))
    fix=lambda t:re.sub(r"\bil(\d+)\b",r"ih\1",re.sub(r"\bml(\d+)\b",r"mh\1",t))
    out=lambda t:print(fix("\n".join(wrap(p) if i==0 or p[:3] in ("def","exa","the","/--") or p[:1] in ("⟨"," ") and "⟨" not in p[:1] else "  "+wrap(p) for i,p in enumerate(t.split("\n")))))
    start('GrownMoreDefs',['GrownMore'],'More strings of the old row whose erased run becomes a new stock, the data')
    print("/-! Markers and inert strings -/\n")
    for d in mdef+idef: out(d)
    print("\n/-! The tapes behind the erased runs -/\n")
    behind={}
    for t,n in trees.items():
        out(f"def {n} : B :=\n{t}")
        y=re.findall(r"\bbt\d+",t); assert len(y)<2
        behind[n]=(y[0] if y else None,len(t))
    print("\n/-! How the new stocks are used -/\n")
    for t,n in kn.items(): out(f"def {n} : Kind :=\n{t}")
    print("\n/-! The strings in front of the first run, and the packet that erases it -/\n")
    for (F,p,S,R),n in heads.items(): out(f"def {n} (o : Bool) (x : B) (v : Turn) : MoreC :=\n⟨{F}, {p}, {S}, {R}, o, x, v⟩")
    print("\n/-! The strings.  even, odd: the numbers of words of the blocks, the first run first.  Runs without a word here can have any length. -/\n")
    if names is not None:
        for i,((h,o,x,v,k),g) in enumerate(items.items()):
            for y in g: names[y[0],tuple(y[1])]=(f'more{i}',x,k)
        return
    L=[]; groups={}
    for i,((h,o,x,v,k),g) in enumerate(items.items()):
        w=', '.join('odd' if b else 'even' for b in g[0][1]); assert all(y[1]==g[0][1] for y in g)
        out(f"/-- Gap {' and '.join(str(y[0]) for y in g)}: {w}. -/\ndef more{i} : MoreC := {h} {o} {x}\n{v}")
        g=groups.setdefault(x,[[],0,[]]); g[1]+=len(v)
        g[0].append(f"theorem more{i}_ok : (more{i}.ok && more{i}.fine && {k}.ok more{i}.v.C && more{i}.x.never) = true := more_step (by decide +kernel) {x}_ok\n")
        L.append(f"(more{i}, {k})")
    out("def moreList : List (MoreC × Kind) := ["+", ".join(L)+"]")
    print("\nend H60438")
    # trees with a common part go to the same file
    def root(n): return n if behind[n][0] in (None,'bt0') else root(behind[n][0])
    joint={}
    for x,g in groups.items(): joint.setdefault(root(x),[]).append(x)
    def need(n): return [] if n is None else need(behind[n][0])+[n]
    size=lambda xs:sum(groups[x][1] for x in xs)+sum(behind[n][1] for n in {n for x in xs for n in need(x)})
    bins=[[] for _ in range(parts)]
    for xs in sorted(joint.values(),key=size,reverse=True): min(bins,key=size).extend(xs)
    for b,xs in enumerate(bins):
        start(f'GrownMore{b+1}',['GrownMoreDefs'],f'The checks for GrownMoreRuns.lean, part {b+1}')
        for n in dict.fromkeys(n for x in xs for n in need(x)):
            y=behind[n][0]
            print(f"private theorem {n}_ok : {n}.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩{'; exact '+y+'_ok' if y else ''})\n")
        for x in xs: files[cur[0]]+=groups[x][0]
        print("end H60438")
    start('GrownMoreRuns',[f'GrownMore{b+1}' for b in range(parts)],'More strings of the old row whose erased run becomes a new stock')
    out(f'''theorem more_ok : ∀ x ∈ moreList, (x.1.ok && x.1.fine && x.2.ok x.1.v.C && x.1.x.never) = true := by
  simp only [moreList, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨{", ".join(f"more{i}_ok" for i in range(len(L)))}⟩''')
    print('''
/-- **The run of a block of n words becomes a stock of n / 2 - 1200 words or more**, for every certificate of the list and all blocks of 3000 words or more that are even or odd as it says (`B.good`).
`B.ans`: what the tapes behind the new levels must answer.  as, b: what the last window of the conversion asks for. -/
theorem more_runs {x : MoreC × Kind} (hx : x ∈ moreList) {n : Nat} (hn : 3000 ≤ n) (ho : n % 2 = x.1.o.toNat) {ms : List Nat} (hm : x.1.x.good ms) {Y : Tape} {r : Nat} (hr : x.1.asks n ms r)
    (hY : x.1.x.ans ms Y r) :
    ∃ m k i X' N' Z as b e, n ≤ 2 * m + 2400 ∧ Trips N' X' Z ∧ runS b as (U k ++ x.1.x.M.dig i) Z12 .D = some e ∧ ((as = [] ∧ b = 0) ∨ (as = [1] ∧ b = 0) ∨ (as = [2] ∧ b = 2)) ∧
      ∀ {Y' : Tape}, Resp as b X' Y' → ∃ l f, Row l f ∧ Trips x.1.packets (app x.1.F (rep (6 * n + 7) [true] (x.1.x.tape ms Y))) (f (app x.1.v.C (rep m wL (app e Y')))) := by
  have h := more_ok x hx
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
  obtain ⟨m, k, i, X', N', Z, a1, a2, a3, a4, a5, H⟩ := more_stock h1 hn ho (B.good_fits _ h4 ms hm) hr hY
  obtain ⟨as, b, e, e1, e2⟩ := window h2 a2 a3 a4
  exact ⟨m, k, i, X', N', Z, as, b, e, a1, a5, e1, e2, fun d => H e1 d⟩

/-- **Where the stock has slow rounds, it lasts** (`more_lasts`). -/
theorem more_slow {C : MoreC} {l : List LOp} (hx : (C, Kind.slow l) ∈ moreList) {n : Nat} (hn : 3000 ≤ n) (ho : n % 2 = C.o.toNat) {ms : List Nat} (hm : C.x.good ms) {Y : Tape} {r0 : Nat}
    (hr : C.asks n ms r0) (hY : C.x.ans ms Y r0) :
    ∃ m k i X' N' Z as b e, n ≤ 2 * m + 2400 ∧ Trips N' X' Z ∧ runS b as (U k ++ C.x.M.dig i) Z12 .D = some e ∧ ((as = [] ∧ b = 0) ∨ (as = [1] ∧ b = 0) ∨ (as = [2] ∧ b = 2)) ∧
      ∃ (X : List Bool) (n0 w c p q g : Nat), 0 < p ∧ q ≤ 7 * p ∧ ∀ {Y' A : Tape}, Resp as b X' Y' → ∀ r m', q * r + m' + n0 = m → Fars (c + g * r) (app e Y') A →
        ∃ t f v, 4 ^ (p * r) ≤ 256 * t + 1 ∧ p * r ≤ v ∧ Row v f ∧
          Trips (C.packets + t) (app C.F (rep (6 * n + 7) [true] (C.x.tape ms Y))) (f (app X (rep (m' + w) wL A))) := by
  have h := more_ok _ hx
  simp only [Bool.and_eq_true, Kind.ok] at h
  exact more_lasts (by simp only [Bool.and_eq_true]; exact h.1) hn ho (B.good_fits _ h.2 ms hm) hr hY

end H60438

#print axioms H60438.more_runs
#print axioms H60438.more_slow''')
    tab={}
    for (h,o,x,v,k),g in items.items():
        for y in g: tab.setdefault(y[0],[]).append(y[1])
    print("-- gaps: "+", ".join(f"{g} ({len(v)})" for g,v in sorted(tab.items())))
    for n,t in files.items():
        with open(lean+n+'.lean','w') as f: f.write("\n".join(t)+"\n")
def last(file,parts=4,name='GrownTwice',pre='last',title='The last strings of the old row with an erased run',mine=lambda x: not simple(x) and x[0] not in BETWEEN,to=('jh','nh','ct','ld','gd'),names=None):
    """GrownTwiceDefs.lean, GrownTwice1.lean ..., GrownTwiceRuns.lean: the cases that need the rules of lean/GrownTwice.lean, or `ask` and `over` of lean/GrownMore.lean"""
    lean=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../lean/')
    fix=lambda t:re.sub(r"\b(il|ml|bt|kd|hd)(\d+)",lambda m:dict(zip(('il','ml','bt','kd','hd'),to))[m[1]]+m[2],t)
    fmt=lambda t:"\n".join(("" if i==0 or p[:3] in ("def","/--","the") else "  ")+wrap(p) for i,p in enumerate(t.split("\n")))
    def write(name,imports,title,body):
        with open(lean+name+'.lean','w') as f: f.write(fix("\n".join("import "+i for i in imports)+f'''

/-!
# {title}: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The strings come from the old row (`py/after/whole_row.cpp`), the theorems from GrownMore.lean and GrownTwice.lean.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

'''+"\n\n".join(body)+"\n\nend H60438\n"))
    kn={}; heads={}; cases=[]
    for l in open(file):
        if l[0]!='[' or ',null]' in l: continue
        x=json.loads(l); assert x[2] and x[3] and x[11][0],x[:5]
        if not mine(x): continue
        v=x[10]; h=(bs(x[5]),prog(x[6]),bs(x[7]),bs(x[8])); h=heads.setdefault(h,f"hd{len(heads)}")
        if x[11][0]==5: typ,k,v='CalmC',None,f"{v[0]}, {v[1]}, {bs(v[2])}, {prog(v[3][1])}"
        else:
            k=kn.setdefault(kind(x[11]),f"kd{len(kn)}")
            if len(v)==4: e=v[3]; typ,v='TwiceC',f"⟨{v[0]}, {v[1]}, {bs(v[2])}, ⟨{prog(e[0])}, {e[1]}, {bs(e[2])}, {bs(e[3])}, {e[4]}, {bs(e[5])}, {e[6]}, {bs(e[7])}⟩⟩"
            else: typ,v='MoreC',turn(v)
        cases.append((x[0],x[1],typ,h,tree(x[9]),v,k))
    if names is not None:
        for i,(g,o,typ,h,x,v,k) in enumerate(cases):
            if typ=='MoreC': names[g,tuple(o)]=(f'{pre}{i}',fix(x),fix(k))
        return
    strs={n:h for h,n in heads.items()}; sub={n:(re.findall(r"\bbt\d+",t)+[None])[0] for t,n in trees.items()}
    D=["/-! Markers and inert strings -/"]+[wrap(d) for d in mdef+idef]+["/-! The tapes behind the erased runs -/"]+[fmt(f"def {n} : B :=\n{t}") for t,n in trees.items()]
    D+=["/-! How the new stocks are used -/"]+[fmt(f"def {n} : Kind :=\n{t}") for t,n in kn.items()]
    D+=["/-! The strings.  even, odd: the numbers of words of the blocks, the first run first.  F, p, S, R: the string in front of the first run, and the packet that erases it. -/"]
    checks={}; lists={'MoreC':[],'TwiceC':[],'CalmC':[]}
    for i,(g,o,typ,h,x,v,k) in enumerate(cases):
        F,p,S,R=strs[h]; n=f"{pre}{i}"
        D.append(f"/-- Gap {g}: {', '.join('odd' if b else 'even' for b in o)}. -/\n"+fmt(f"def {n} : {typ} :=\n⟨{F}, {p}, {S}, {R}, {boo(o[0])}, {x},\n{v}⟩"))
        c={'MoreC':f"({n}.ok && {n}.fine && {k}.ok {n}.v.C && {n}.x.never) = true := more_step",'TwiceC':f"({n}.ok && {n}.fine && {k}.ok {n}.v.e.C && {n}.x.never) = true := twice_step",'CalmC':f"({n}.ok && {n}.x.never) = true := calm_step"}[typ]
        checks.setdefault(x,[]).append(f"theorem {n}_ok : {c} (by decide +kernel) {x}_ok"); lists[typ].append((n,k))
    for t,n,ty in (('MoreC',pre+'More','MoreC × Kind'),('TwiceC',pre+'Twice','TwiceC × Kind'),('CalmC',pre+'Calm','CalmC')):
        if not lists[t]: continue
        D.append(wrap(f"def {n} : List ({ty}) := ["+", ".join(a if k is None else f"({a}, {k})" for a,k in lists[t])+"]"))
    write(name+'Defs',['GrownTwice'],title+', the data',D)
    need=lambda n:[] if n is None else need(sub[n])+[n]
    text={n:t for t,n in trees.items()}; root=lambda n:need(n)[0]; joint={}
    for x in checks: joint.setdefault(root(x),[]).append(x)
    size=lambda xs:sum(len(text[n]) for n in {n for x in xs for n in need(x)})+sum(3000*len(checks[x]) for x in xs)
    bins=[[] for _ in range(parts)]
    for xs in sorted(joint.values(),key=size,reverse=True): min(bins,key=size).extend(xs)
    for b,xs in enumerate(bins):
        T=[f"private theorem {n}_ok : {n}.ok = true := B.step (by decide +kernel) (by rintro _ ⟨⟩{'; exact '+sub[n]+'_ok' if sub[n] else ''})" for n in dict.fromkeys(n for x in xs for n in need(x))]
        write(f'{name}{b+1}',[name+'Defs'],f'The checks for {name}Runs.lean, part {b+1}',T+[c for x in xs for c in checks[x]])
    R=[]; slow=[n for t,n in kn.items() if t.startswith('.slow')]; sl=lambda k:k in slow
    for t,n,ty,c in (('MoreC',pre+'More','x','(x.1.ok && x.1.fine && x.2.ok x.1.v.C && x.1.x.never)'),('TwiceC',pre+'Twice','x','(x.1.ok && x.1.fine && x.2.ok x.1.v.e.C && x.1.x.never)'),('CalmC',pre+'Calm','x','(x.ok && x.x.never)')):
        if not lists[t]: continue
        z=[a+"_ok" for a,_ in lists[t]]
        R.append(f"theorem {n}_ok : ∀ x ∈ {n}, {c} = true := by\n  simp only [{n}, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]\n"+wrap(f"  exact {z[0] if len(z)==1 else '⟨'+', '.join(z)+'⟩'}"))
    concl=lambda ex,far:f'''    ∃ m k i X' N' Z as b e, n ≤ 2 * m + 2400 ∧ Trips N' X' Z ∧ runS b as (U k ++ C.x.M.dig i) Z12 .D = some e ∧ ((as = [] ∧ b = 0) ∨ (as = [1] ∧ b = 0) ∨ (as = [2] ∧ b = 2)) ∧
      ∃ (X : List Bool) (n0 w c p q g : Nat), 0 < p ∧ q ≤ 7 * p ∧ ∀ {{Y' A : Tape}}, Resp as b X' Y' → ∀ r m', q * r + m' + n0 = m → Fars {far} (app e Y') A →
        ∃ t f v, 4 ^ (p * r) ≤ 256 * t + 1 ∧ p * r ≤ v ∧ Row v f ∧
          Trips (C.packets + t) (app C.F (rep (6 * n + 7) [true] (C.x.tape ms Y))) (f (app X (rep (m' + w) wL A))) := by
  have h := {ex}_ok _ hx
  simp only [Bool.and_eq_true, Kind.ok] at h
  exact {'more' if ex==pre+'More' else 'twice'}_lasts (by simp only [Bool.and_eq_true]; exact h.1) hn ho (B.good_fits _ h.2 ms hm) hr hY'''
    for ty,ex,v,far,app2 in (('MoreC',pre+'More','x.1.v','',"(app e Y')"),('TwiceC',pre+'Twice','x.1.v.e',"Fars x.1.v.e.ks.length (app e Y') A → ",'A')):
        if not lists[ty]: continue
        z='more' if ex==pre+'More' else 'twice'
        R.append(f'''/-- **The run of a block of n words becomes a stock of n / 2 - 1200 words or more**, for all blocks of 3000 words or more that are even or odd as the certificate says (`B.good`).
`B.ans`: what the tapes behind the new levels must answer.  as, b: what the last window of the conversion asks for.{'  The packet crosses the new stock before it comes back (`Fars`).' if far else ''} -/
theorem {ex}_runs {{x : {ty} × Kind}} (hx : x ∈ {ex}) {{n : Nat}} (hn : 3000 ≤ n) (ho : n % 2 = x.1.o.toNat) {{ms : List Nat}} (hm : x.1.x.good ms) {{Y : Tape}} {{r : Nat}} (hr : x.1.asks n ms r)
    (hY : x.1.x.ans ms Y r) :
    ∃ m k i X' N' Z as b e, n ≤ 2 * m + 2400 ∧ Trips N' X' Z ∧ runS b as (U k ++ x.1.x.M.dig i) Z12 .D = some e ∧ ((as = [] ∧ b = 0) ∨ (as = [1] ∧ b = 0) ∨ (as = [2] ∧ b = 2)) ∧
      ∀ {{Y'{' A' if far else ''} : Tape}}, Resp as b X' Y' → {far}∃ l f, Row l f ∧ Trips x.1.packets (app x.1.F (rep (6 * n + 7) [true] (x.1.x.tape ms Y))) (f (app {v}.C (rep m wL {app2}))) := by
  have h := {ex}_ok x hx
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
  obtain ⟨m, k, i, X', N', Z, a1, a2, a3, a4, a5, H⟩ := {z}_stock h1 hn ho (B.good_fits _ h4 ms hm) hr hY
  obtain ⟨as, b, e, e1, e2⟩ := window h2 a2 a3 a4
  exact ⟨m, k, i, X', N', Z, as, b, e, a1, a5, e1, e2, fun d => H e1 d⟩''')
    for ty,ex,far in (('MoreC',pre+'More','(c + g * r)'),('TwiceC',pre+'Twice','(C.v.e.ks.length + (c + g * r))')):
        if not any((k or '').startswith('kd') and sl(k) for _,k in lists[ty]): continue
        R.append(f'''/-- **The erased run becomes a stock with slow rounds, and it lasts**, for blocks of 3000 words or more that are even or odd as the certificate says (`B.good`).  `B.ans`: the assumptions. -/
theorem {ex}_slow {{C : {ty}}} {{l : List LOp}} (hx : (C, Kind.slow l) ∈ {ex}) {{n : Nat}} (hn : 3000 ≤ n) (ho : n % 2 = C.o.toNat) {{ms : List Nat}} (hm : C.x.good ms) {{Y : Tape}} {{r0 : Nat}}
    (hr : C.asks n ms r0) (hY : C.x.ans ms Y r0) :
'''+concl(ex,far))
    calm=', '.join(sorted(f"{c[0]} ({', '.join('odd' if b else 'even' for b in c[1])})" for c in cases if c[2]=='CalmC'))
    if calm: R.append('''/-- **At the gaps GAPS the largest digit counts on**, no packet makes a stock out of it. -/
theorem PREFIXCalm_runs {C : CalmC} (hx : C ∈ PREFIXCalm) {n : Nat} (hn : 3000 ≤ n) (ho : n % 2 = C.o.toNat) {ms : List Nat} (hm : C.x.good ms) {Y : Tape} {r : Nat} (hr : fill n + 1000 ≤ r)
    (hY : C.x.ans ms Y r) :
    ∃ Z k R, 1000 ≤ k ∧ r ≤ R + (fill n + 1000) ∧ ∀ j, j ≤ R → ∃ f Y', Row (levs C.p + levs C.q) f ∧ Has C.x.M Z (k + j) (R - j) Y' ∧
      Trips (C.packets + 4 ^ (levs C.p + levs C.q) * j) (app C.F (rep (6 * n + 7) [true] (C.x.tape ms Y))) (f Y') := by
  have h := PREFIXCalm_ok _ hx
  simp only [Bool.and_eq_true] at h
  exact calm_lasts h.1 hn ho (B.good_fits _ h.2 ms hm) hr hY'''.replace('PREFIX',pre).replace('GAPS',calm))
    write(name+'Runs',[f'{name}{b+1}' for b in range(parts)],title,R)
    tab={}
    for g,o,*_ in cases: tab[g]=tab.get(g,0)+1
    with open(lean+name+'Runs.lean','a') as f:
        f.write("\n"+"\n".join(f"#print axioms H60438.{t}" for t in re.findall(r'theorem (\w+_(?:runs|slow)) ','\n'.join(R)))+"\n-- gaps: "+", ".join(f"{g} ({n})" for g,n in sorted(tab.items()))+"\n")
def first(file,names=None):
    """GrownFirst*.lean: strings of lean/GrownRuns.lean, as certificates of lean/GrownMore.lean"""
    last(file,1,'GrownFirst','first','Strings of the old row with a level before the next run',lambda x: x[0] in FIRST,('jf','nf','cf','lf','gf'),names)
def between(file,names=None):
    """GrownBetween*.lean: the gaps where a string stands between two runs that one packet erases (`sep`)"""
    last(file,1,'GrownBetween','betw','The strings of the old row with a string between two erased runs',lambda x: x[0] in BETWEEN,('jb','nb','cb','lb','gb'),names)
def nodes(x,segs):
    """The tree of the certificate x: the kind of each node, and the string behind its new level.  The last one goes on to the end of the cells (segs), rest: this part.  None: a kind that lean/GrownAns.lean does not have."""
    out=[]; b=x[9]; d=1
    while b[0] in ('run','sep'):
        t=b[-1][4]; out.append((t[0],'' if t[0]=='calm' else t[-1])); b=b[-2]; d+=1
    if b[0]!='lev' or any(t[0]=='over' for t in out) or d!=len(segs)-1: return None
    c=str(int(b[1]))+b[2]; assert segs[d].startswith(c)
    rest=segs[d][len(c):]
    return out+[('lev',b[-1]+rest)],rest
def cases(certs,segfile):
    segs={l.split()[0]:l.split()[1:] for l in open(segfile)}
    for f in certs:
        for l in open(f):
            if l[0]=='[' and ',null]' not in l:
                x=json.loads(l); n=nodes(x,segs[str(x[0])])
                if n and x[11][0]==1 and len(x[10])!=4: yield x,n
def levels(segfile,*certs):
    """The new levels of the certificates, for crossings.cpp: gap, the string behind the level, its marker with the digits 0 to 3"""
    seen={}
    for x,(o,rest) in cases(certs,segfile):
        b=x[9]; n=0
        while b[0]!='lev':
            t=b[-1][4]; b=b[-2]; n+=1
            if t[0]=='lev': seen[x[0],t[-1],*t[-2]]=1
        seen[x[0],b[-1]+rest,*b[-2]]=1
    for t in seen: print(*t)
def seeds(file,segfile,*certs):
    """The new levels of the certificates that `answers` takes, for hand_levels.lean: 1 in front of a stock or 0 in front of a digit, the marker with the digits 0 to 3, the string behind the level"""
    seen={}; bad={(x[0],x[1]) for x in map(json.loads,open(file)) if x[2] is None}
    for x,(o,rest) in cases(certs,segfile):
        if bad&set(o): continue
        b=x[9]
        while b[0]!='lev':
            t=b[-1][4]; b=b[-2]
            if t[0]!='calm': seen[(int(t[0]=='conv'),*t[-2],t[-1])]=1
        seen[(0,*b[-2],b[-1]+rest)]=1
    for t in seen: print(*t)
def below(segfile,*certs):
    """The strings that must answer, for `long_strings.lean below`"""
    for t in dict.fromkeys(t for x,(o,_) in cases(certs,segfile) for t in o if t[0]!='calm'): print(*t)
def level(M,b,S): return json.dumps([list(M),b,S])
def weights(L):
    """The smallest weights for `Cell.fit`: from a level to the next one the weight falls by 18 more than the crossings get fewer."""
    step={k:(level(*x[6]),max(c[5]-c[6] for c in x[7:11])) for k,x in L.items()}
    w={k:120 for k in L}
    for _ in range(len(L)+1):
        old=dict(w)
        for k,(n,d) in step.items(): w[k]=max(w[k],w[n]+18+d)
        if old==w: return w
    sys.exit('the crossings do not get fewer on a cycle of levels')
def header(imp,title,body):
    return "\n".join("import "+i for i in imp)+f"""

/-!
# {title}: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

WRITTEN
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

"""+"\n\n".join(body)+"\n\nend H60438\n"
def left(p):
    """`front`: the inert cells that a program leaves"""
    t=''
    for o in p:
        if o[0]=='l': break
        if o[0]=='i': t+='110101'*o[1]+o[2]
    return t
def lleft(l): return ''.join(left(r[1]) for r in l if r[0]=='r')
def namer(names,defs):
    """Functions that write the parts of a level.  defs: the definitions, names: the names of the long terms"""
    def name(p,ty,t):
        """Long terms that are used more than once get a name."""
        if t not in names: names[t]=f"{p}{sum(n[:len(p)]==p for n in names.values())}"; defs.append(f"def {names[t]} : {ty} :=\n"+wrap("  "+t))
        return names[t]
    def st(t): return name('ns','List Bool',bs(t)) if len(t)>60 else f"({bs(t)})"
    def pr(p): return name('np','List Op',prog(p)) if len(p)>12 else prog(p)
    def lo(r): return name('no','LOp',lop(r)) if len(lop(r))>40 else lop(r)
    def ls(l): return name('nl','List LOp',"["+", ".join(map(lo,l))+"]") if l else '[]'
    def kd(k):
        k=list(k)
        if k[0]==1: return name('nk','Kind',f".slow {ls(k[1])}")
        if k[0]==3: return name('nk','Kind',f".third ⟨{', '.join(map(bs,k[3:6]))}⟩ {ls(k[1])} {k[2]}")
        return name('nk','Kind',f".fast {ls(k[1])} {ls(k[2])} ({bs(k[3])}) {k[4]} {k[5]} {k[6]}")
    def kop(o): return f".q {o[1]} {st(o[2])} {o[3]}" if o[0]=='q' else f".f {o[1]} {st(o[2])} {o[3]} {st(o[4])}"
    def back(b): return f"(.go {b[0]})" if len(b)==1 else f"(.turn {b[0]} {st(b[1])} {b[2]})"
    def fin(e):
        if e[0]=='calm': return f".calm {st(e[1])} {st(e[2])} {pr(e[3])}"
        if e[0]=='turn': return f".turn {st(e[1])} {st(e[2])} {pr(e[3])} {e[4]} {st(e[5])} {st(e[6])} {e[7]} {st(e[8])} {kd(e[9])}"
        if e[0]=='turn2': return f".turn2 {st(e[1])} {st(e[2])} ⟨{pr(e[3])}, {e[4]}, {st(e[5])}, {st(e[6])}, {e[7]}, {st(e[8])}, {e[9]}, {st(e[10])}⟩ {kd(e[11])}"
        if e[0]=='loop': return f".loop {st(e[1])} {e[2]} {st(e[3])} {back(e[4])} {st(e[5])} ({kop(e[6])})"
        return f".cross {st(e[1])} {e[2]} {st(e[3])} {back(e[4])} {st(e[5])} [{', '.join(map(kop,e[6]))}] {e[7]} {e[8]} {st(e[9])} {st(e[10])} {kd(e[11])}"
    def cell(c): return name('nc','Cell',f"⟨{c[0]}, {c[1]}, {st(c[2])}, {pr(c[3])}, {fin(c[4])}⟩")
    return name,st,pr,ls,cell
def write_nodes(nodes,w,parts):
    """The definitions of the levels, their checks, and the theorems that put the checks together.  parts: from `namer`"""
    name,st,pr,ls,cell=parts
    def plan(a): return name('na','SlowC',f"⟨{st(a[0])}, {pr(a[1])}, {a[2]}, {st(a[3])}, {st(a[4])}, {a[5]}, {st(a[6])}, {ls(a[7])}⟩")
    def path(p):
        if p[0]=='dig': return f".dig {pr(p[1])}"
        if p[0]=='turn': return f".turn {pr(p[1])} {p[2]} {st(p[3])} {st(p[4])} {p[5]} {st(p[6])} {ls(p[7])} {p[8]}"
        return f".stock {ls(p[1])} {p[2]}"
    def key(k): return name('ny','Key',f"⟨{name('nm','Mark',mk(k[0]))}, {boo(k[1])}, {st(k[2])}, {w[level(*k)]}⟩")
    out=[]
    checks={}; whole=[]
    def check(p,cost,t):
        """Equal checks are done once.  cost: about how long this one takes"""
        if t not in checks: checks[t]=(f"{p}{sum(n[0][:len(p)]==p for n in checks.values())}",cost)
        return checks[t][0]
    def work(p,s): return len(json.dumps(p))*len(s)
    for i,x in enumerate(nodes):
        t=f"⟨{key(x[0])}, {plan(x[2])}, {ls(x[3])}, {path(x[4])}, {x[5]}, {key(x[6])}, {', '.join(cell(c) for c in x[7:11])}⟩"
        W=x[4]; I=left(W[1]) if W[0]=='dig' else left(W[1])+lleft(W[7]) if W[0]=='turn' else lleft(W[1])
        v=[check('hs',1,f"node{i}.small {st(I)} = true"),check('hp',work(x[2][1],x[2][0])+30000*x[0][1],f"node{i}.plan = true"),check('hw',work(W[1],x[0][2]),f"node{i}.walk = true")]
        for d in range(4):
            c=x[7+d]; f=c[4]; q=f[3] if f[0] in ('calm','turn','turn2') else []
            v.append(check('hc',work(q,f[2])+5000,f"{cell(c)}.ok (U 2 ++ ({name('nm','Mark',mk(x[0][0]))}.m{d} ++ {st(I)})) = true"))
        whole.append(wrap(f"theorem node{i}_ok : node{i}.ok = true := Node.of {' '.join(v)}"))
        out.append(f"def node{i} : Node :=\n"+wrap("  "+t))
    return out,checks,whole
def hands(*files,parts=8):
    """GrownNodesDefs.lean: the levels, from hand_levels.lean.  GrownNodes1.lean ...: the checks.  GrownNodes.lean: the list is closed"""
    lean=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../lean/')
    L={}
    for f in files:
        for l in open(f):
            x=json.loads(l); assert x[1] is True,x[0]
            L[level(*x[0])]=x
    w=weights(L); defs=[]; names={}
    words=namer(names,defs); name=words[0]
    out,checks,whole=write_nodes(L.values(),w,words)
    fix=lambda t:re.sub(r"\bil(\d+)\b",r"iy\1",re.sub(r"\bml(\d+)\b",r"my\1",t))
    N=range(len(L))
    body=["/-! Strings and programs -/"]+[wrap(d) for d in mdef+idef]+defs+["/-! The levels -/"]+out+[wrap("def nodeList : List Node := ["+", ".join(f"node{i}" for i in N)+"]")]
    done='Written by `py/after/hand_levels.lean` and `py/after/erased_runs.py`; Lean checks every level.  The theorems are in GrownLevels.lean.'
    put=lambda f,*a:open(lean+f+'.lean','w').write(header(*a).replace('WRITTEN',done))
    put('GrownNodesDefs',['GrownLevels'],'The levels, the data',map(fix,body))
    size=[0]*parts; body=[[] for _ in size]
    for t,(n,c) in sorted(checks.items(),key=lambda y:-y[1][1]):
        p=size.index(min(size)); size[p]+=c; body[p].append(wrap(f"theorem {n} : {t} := by decide +kernel"))
    for p,b in enumerate(body): put(f'GrownNodes{p+1}',['GrownNodesDefs'],f'The checks for GrownNodes.lean, part {p+1}',b)
    top=max(w.values())
    put('GrownNodes',[f'GrownNodes{p+1}' for p in range(parts)],'The levels',whole+[f"""theorem node_ok : ∀ N ∈ nodeList, N.ok = true := by
  simp only [nodeList, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
"""+wrap("  exact ⟨"+", ".join(f"node{i}_ok" for i in N)+"⟩"),"""theorem node_next : (nodeList.all fun N => nodeList.any fun N1 => decide (N1.K = N.K1)) = true := by decide +kernel""",
"""/-- **The list is closed**: behind every level stands one of the list. -/
theorem node_closed : Closed nodeList := fun N hN => ⟨node_ok N hN, by
  obtain ⟨N1, h1, h2⟩ := List.any_eq_true.mp (List.all_eq_true.mp node_next N hN)
  exact ⟨N1, h1, of_decide_eq_true h2⟩⟩""",f"theorem node_weight : (nodeList.all fun N => decide (N.K.w ≤ {top})) = true := by decide +kernel"])
    print(len(L),'levels, the largest weight is',top)
def row(file):
    """GrownRowCells.lean: the counter at a gap of the real run, from gap_tape.py and hand_levels.lean"""
    L=[json.loads(l) for l in open(file)]; assert None not in L
    a=next(i for i,x in enumerate(L) if x[0]=='c'); top,(_,n0,C,prog),(_,m,E),deep=L[:a],L[a],L[a+1],L[a+2:]
    defs=[]; names={}; cell=namer(names,defs)[-1]; marks={}; inks={}; steps={}; checks=[]
    def nm(D,p,ty,x,t): return D.setdefault(x,(f"{p}{len(D)}",f"def {p}{len(D)} : {ty} := {t}"))[0]
    mark=lambda M: nm(marks,'gm','Mark',tuple(M),mk(M))
    ink=lambda I: nm(inks,'gi','List Bool',I,bs(I))
    def piece(x): return [f".lev {mark(x[3])} {x[2]} {x[1]-1}"]+[f".ink {ink(I)} {n-1}" for I,n in x[4]]
    k=sum(bool(x[5]) for x in top); row=[]
    for x,y in zip(top[:k],top[1:]):
        t=f"⟨[{', '.join(f'({ink(I)}, {n-1})' for I,n in x[4])}], {mark(y[3])}, {', '.join(map(cell,x[5]))}⟩"
        if t not in steps: steps[t]=f"gs{len(steps)}"; checks.append(f"theorem {steps[t]}_ok : {steps[t]}.ok {mark(x[3])} = true := by decide +kernel")
        row.append(steps[t])
    fix=lambda t:re.sub(r"\bn([a-z])(\d+)\b",r"r\1\2",re.sub(r"\b([im])l(\d+)\b",r"\1w\2",t))
    lists=["def gapRow : List Step := ["+", ".join(row)+"]",
        "/-- The words (less one) and the digits of the row. -/\ndef gapAt : List (Nat × Nat) := ["+", ".join(f"({x[1]-1}, {x[2]})" for x in top[1:k+1])+"]",
        "/-- The rest of the counter in front of the stock. -/\ndef gapRest : List Piece := ["+", ".join([f".ink {ink(I)} {n-1}" for I,n in top[k][4]]+[p for x in top[k+1:] for p in piece(x)])+"]",
        "/-- The counter behind the stock. -/\ndef gapDeep : List Piece := ["+", ".join(p for x in deep for p in piece(x))+"]",
        f"/-- The string right of the stock. -/\ndef gapC : List Bool := U {n0} ++ {bs(C)}",f"def gapL : List LOp := {lops(prog)}",
        f"/-- The string left of the stock. -/\ndef gapE : List Bool := {bs(E)}",f"def gapM : Nat := {m}"]
    body=["/-! Strings and programs -/"]+[fix(wrap(d)) for d in mdef+idef+defs]+[wrap(d) for D in (marks,inks) for _,d in D.values()]+["/-! The first digits -/"]
    body+=[fix(wrap(f"def {n} : Step := {t}")) for t,n in steps.items()]+["/-! The tape -/"]+[wrap(fix(l)) for l in lists]
    body+=["/-! The checks -/"]+checks+["theorem gapRow_ok : rowOk "+mark(top[0][3])+" gapRow := ⟨"+", ".join(n+"_ok" for n in row)+", trivial⟩"]
    done='Written by `py/after/gap_tape.py`, `py/after/hand_levels.lean` and `py/after/erased_runs.py`; Lean checks every step.  The theorems are in GrownRow.lean and GrownCounter.lean.'
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../lean/GrownRowCells.lean'),'w') as f: f.write(header(['GrownRow','Shield'],'The real counter at a gap',body).replace('WRITTEN',done))
    print(k,'steps of',len(steps),'kinds; the first digit:',top[0][1]-1,'words + 1, digit',top[0][2],', digits in the counter:',len(top),', behind the stock:',len(deep))
def answers(file,segfile,mc,mf):
    """GrownAnswers.lean: the certificates whose row further back answers (lean/GrownAns.lean)"""
    lean=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../lean/')
    P={}
    for l in open(file):
        x=json.loads(l); P[x[0],x[1]]=x[2]
    names={}
    for f,c in ((more,mc),(last,mc),(between,mc),(first,mf)):
        trees.clear(); f(c,names=names)
    rests={}; deep={}; L=[]; tab={}; skip={}
    for x,(o,rest) in cases((mc,mf),segfile):
        key=(x[0],tuple(x[1]))
        if any(t[0]!='calm' and P[t] is None for t in o) or key not in names: skip[x[0]]=skip.get(x[0],0)+1; continue
        n,t,k=names[key]; r=rests.setdefault(bs(rest),f"rest{len(rests)}"); deep[t,r]=1
        y=(n,k,r); L.append(y) if y not in L else None; tab.setdefault(x[0],[]).append(x[1])
    ks=sorted({k for _,k,_ in L},key=lambda k:int(k[2:]) if k[2:].isdigit() else 0)
    body=["/-! The cells between the certificates and the new counter -/"]+[wrap(f"def {n} : List Bool := {t}") for t,n in rests.items()]
    body+=[f"theorem {t}_{r} : {t}.deep nodeList {r} = true := by decide +kernel" for t,r in deep]
    body+=[f"theorem {k}_short : {k}.short = true := by decide" for k in ks]
    body.append(wrap("def sureList : List (MoreC × Kind × List Bool) := ["+", ".join(f"({n}, {k}, {r})" for n,k,r in L)+"]"))
    tree_of={n:t for n,t,_ in names.values()}
    body.append("theorem sure_ok : ∀ x ∈ sureList, (x.1.ok && x.2.1.last x.1.v.C && x.1.x.deep nodeList x.2.2) = true := by\n  simp only [sureList, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]\n"+wrap("  exact ⟨"+", ".join(f"sure_step {n}_ok {k}_short {tree_of[n]}_{r}" for n,k,r in L)+"⟩"))
    body.append("""/-- **The string in front of the gap answers C packets**, for every certificate of the list.  n, ms: the words of the blocks of the erased runs.  C can be as large as 4^r / 256, for blocks of about 2^(r / 4 + 51)
words or more.  The digit Y0 of the new counter stands behind the string.  Assumed (`hH`): when this digit has become a stock and two or three of its words are left, 6 (r / 4) + 101 crossings get through. -/
theorem sure_runs {x : MoreC × Kind × List Bool} (hx : x ∈ sureList) {M0 : Mark} (hM : M0.ok = true) {W0 Y0 : Tape} {k0 n0 r C : Nat} (hY : Own M0 W0 k0 n0 Y0) (hC : Long C W0)
    (hH : Hands M0 W0 (6 * (r / 4) + 101) C (r / 4 + 46)) (hk : 2 ^ (r / 4 + 51) ≤ k0) (hR : 3 * n0 + k0 + 2 * 2 ^ (r / 4 + 51) ≤ 12 * C) (hN : 256 * C + 1 ≤ 4 ^ r) {n : Nat} (hn : 2 ^ (r / 4 + 51) ≤ fill n)
    (ho : n % 2 = x.1.o.toNat) {ms : List Nat} (hm : x.1.x.room (2 ^ (r / 4 + 51)) C ms) (hK : 2 * (x.1.x.top ms + fill n + 7000) ≤ C) :
    Long C (app x.1.F (rep (6 * n + 7) [true] (x.1.x.tape ms (app x.2.2 Y0)))) := by
  have h := sure_ok x hx
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨l, e, h4, h5⟩ := Kind.last_slow h2
  have h6 := h1
  simp only [MoreC.ok, Bool.and_eq_true] at h6
  have z := sizes hN
  exact more_sure h1 h4 h5 z hn ho hK (B.sure z node_closed node_weight hM hY hC hH hk (z.fits hR) _ h6.2 h3 _ hm) hN""")
    done='Written by `py/after/long_strings.lean` and `py/after/erased_runs.py`; Lean checks every program.  The theorems are in GrownAns.lean, the levels in GrownNodes.lean.'
    with open(lean+'GrownAnswers.lean','w') as f: f.write(header(['GrownAns','GrownMoreRuns','GrownBetweenRuns','GrownTwiceRuns','GrownFirstRuns','GrownNodes'],'The row further back answers',body).replace('WRITTEN',done)+"\n#print axioms H60438.sure_runs\n-- gaps: "+", ".join(f"{g} ({len(v)})" for g,v in sorted(tab.items()))+"\n")
    print(len(L),'cases, gaps',{g:len(v) for g,v in sorted(tab.items())},'not:',skip)
def string(file):
    """The string at the gap of `gap_tape.py erased`, for `long_strings.lean more`: the first packet of the gap goes over the string without its first cells"""
    _,n,F,G=open(file).readline().split(); assert F.startswith('1111111101') and int(n)%6==1
    print(1,'110101'+F[10:],G)
def one(segfile,file):
    """The certificate for the gap of the real run (a block with an even number of words), and the cells between it and the counter"""
    _,F,G=open(segfile).read().split()
    for l in open(file):
        if l[0]=='[' and ',null]' not in l:
            x=json.loads(l)
            if x[1]==[False]: b=x[9]; assert x[11][0]==5 and b[0]=='lev' and x[5]==F; c=str(int(b[1]))+b[2]; assert G.startswith(c); return x,G[len(c):]
def seed(segfile,file):
    """The level behind this string, for hand_levels.lean"""
    x,rest=one(segfile,file); b=x[9]; print(0,*b[-2],b[-1]+rest)
def erased(file,segfile,cert,new,old):
    """GrownErasedCells.lean: the gap of the real run behind which a packet erases a run of ones"""
    L=[json.loads(l) for l in open(file)]; (_,n,_,G),L=L[0],L[1:]; a=next(i for i,x in enumerate(L) if x[0]!='u'); top,S=L[:a],L[a]; assert S[0]=='s' and n%12==7
    x,rest=one(segfile,cert); nodes={level(*y[0]):y for f in (new,old) for y in map(json.loads,open(f))}
    w=weights(nodes); have={level(*json.loads(l)[0]) for l in open(old)}; mine=[y for k,y in nodes.items() if k not in have]; assert all(y[1] is True for y in mine) and max(w.values())<=175
    defs=[]; names={}; parts=namer(names,defs); name,st,pr,ls,cell=parts; mark=lambda M: name('nm','Mark',mk(M)); ink=lambda I: name('nj','List Bool',bs(I))
    out,checks,whole=write_nodes(mine,w,parts)
    b=x[9]; v=x[10]; lev=f".lev {boo(b[1])} ({bs(b[2])}) ({bs(b[3])}) {b[4]} {prog(b[5])} {b[6]} {mark(b[7])} ({bs(b[8])})"
    def piece(y): return [f".lev {mark(y[3])} {y[2]} {y[1]-1}"]+[f".ink {ink(I)} {m-1}" for I,m in y[4]]
    g=0; k=0
    while g<=161: g+=min(c[6]-c[5] for c in top[k][5]); k+=1
    steps={}; row=[]; ok=[]
    for y,z in zip(top[:k],top[1:]):
        t=f"⟨[{', '.join(f'({ink(I)}, {m-1})' for I,m in y[4])}], {mark(z[3])}, {', '.join(map(cell,y[5]))}⟩"
        if t not in steps: steps[t]=f"eg{len(steps)}"; ok.append(f"theorem {steps[t]}_ok : {steps[t]}.ok {mark(y[3])} = true := by decide +kernel")
        row.append(steps[t])
    m0=mark(top[0][3]); rest_=[f".ink {ink(I)} {m-1}" for I,m in top[k][4]]+[p for y in top[k+1:] for p in piece(y)]
    lists=["def erNodes : List Node := ["+", ".join(f"enode{i}" for i in range(len(mine)))+"]",
        "/-- The string at the gap, and the packet that erases the run. -/\ndef erC : CalmC :=\n"+f"  ⟨{bs(x[5])}, {prog(x[6])}, {bs(x[7])}, {bs(x[8])}, false, {lev}, {v[0]}, {v[1]}, {bs(v[2])}, {prog(v[3][1])}⟩",
        f"/-- The cells between the certificate and the counter. -/\ndef erRest : List Bool := {bs(rest)}",
        f"/-- The string behind the run. -/\ndef erG : List Bool := {bs(G)}",
        f"/-- The words of the block of the run. -/\ndef erN : Nat := {(n-7)//6}",
        "def erRow : List Step := ["+", ".join(row)+"]",
        "/-- The words (less one) and the digits of the row. -/\ndef erAt : List (Nat × Nat) := ["+", ".join(f"({y[1]-1}, {y[2]})" for y in top[1:k+1])+"]",
        "/-- The rest of the counter. -/\ndef erMore : List Piece := ["+", ".join(rest_)+"]",
        "/-- The counter in front of the string `erS`. -/\ndef erTop : List Piece := "+f".lev {m0} {top[0][2]} {top[0][1]-1} :: rowP erRow erAt erMore",
        f"/-- What stands behind the counter: neither a digit nor a string with a stock. -/\ndef erS : List Bool := U {S[1]} ++ {bs(S[2])}",
        f"/-- What it does with the first packets, before the tape behind it is asked. -/\ndef erP : List Op := {prog(S[3])}"]
    fix=lambda t:re.sub(r"\bnode(\d+)",r"enode\1",re.sub(r"\bn([a-z])(\d+)\b",r"e\1\2",re.sub(r"\b([im])l(\d+)\b",r"\1z\2",re.sub(r"\bh([spwc])(\d+)\b",r"x\1\2",t))))
    w2=lambda t:"\n".join(wrap(l) for l in t.split("\n"))
    body=["/-! Strings and programs -/"]+[w2(d) for d in mdef+idef+defs]+["/-! The new levels -/"]+out+["/-! The first digits -/"]+[wrap(f"def {m} : Step := {t}") for t,m in steps.items()]+["/-! The tape -/"]+[w2(l) for l in lists]
    body+=["/-! The checks -/"]+[wrap(f"theorem {m} : {t} := by decide +kernel") for t,(m,_) in checks.items()]+whole+ok
    body+=["theorem erNodes_ok : ∀ N ∈ erNodes, N.ok = true := by\n  simp only [erNodes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]\n  exact ⟨"+", ".join(f"node{i}_ok" for i in range(len(mine)))+"⟩",
        "theorem erRow_ok : rowOk "+m0+" erRow := ⟨"+", ".join(m+"_ok" for m in row)+", trivial⟩"]
    done='Written by `py/after/gap_tape.py`, `py/after/long_strings.lean`, `py/after/hand_levels.lean` and `py/after/erased_runs.py`; Lean checks every step.  The theorems are in GrownErased.lean.'
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../lean/GrownErasedCells.lean'),'w') as f: f.write(header(['GrownCounter','GrownTwice'],'A real gap where a packet erases a run',map(fix,body)).replace('WRITTEN',done))
    print(len(mine),'new levels,',k,'steps, gain',g,',',len(top),'digits')
def used_parts(file,cert):
    """The certificate for the run that is used up, the rounds that it lasts, and the string that is left then"""
    g=open(file).readline().split(); n,G=int(g[1]),g[3]; c=json.loads(open(cert).readline())[-1]; e,b,(_,_,a,A,_,p)=c[2],c[5],c[6]
    k,x=divmod(n-e-3,2); assert x==0 and G.startswith('010')
    r,j=divmod(k-b-a,p); return n,G,c,r,j,A+'10'*j+'1'*6+G[3:]
def used_one(file):
    """The string at the gap of `gap_tape.py used`, for long_strings.lean"""
    _,n,F,_=open(file).readline().split(); assert F.startswith('1111111101'); print(1,'110101'+F[10:],n,0)
def used_ask(file,cert):
    """The questions for hand_levels.lean: the string that is left (q), the digits up to the repeated words, the last digits (u)"""
    L=[l.split() for l in open(file)]; k=next(i for i,l in enumerate(L) if l[0]=='p'); I=L[k][2]
    print('q',used_parts(file,cert)[-1])
    for l in L[1:k-1]: print(*l)
    print(*L[k-1])
    for l in L[k+3:]: print(*l)
def used(file,cert,cells):
    """GrownUsedCells.lean"""
    L=[l.split() for l in open(file)]; k=next(i for i,l in enumerate(L) if l[0]=='p'); I,J=L[k],L[k+1]
    n,G,c,r,j,S=used_parts(file,cert); X=[json.loads(l) for l in open(cells)]; q,X=X[0][1],X[1:]; top,X=X[:k-2],X[k-2:]; d,X=X[0],X[1:]; assert q[0]==S and d[0]=='u' and [y[2] for y in top+[d]]==[3,2,3,3,3,2,3]
    defs=[]; names={}; name,st,pr,ls,cell=namer(names,defs); mark=lambda M: name('nm','Mark',mk(M)); ink=lambda t: name('nj','List Bool',bs(t))
    # the digits that the four blocks show when they have become stocks (computed from the numbers; GrownUsed.lean proves them)
    last=[3,0,2,1]; cells_=[f"/-- Digit {i+1} shows {a} when it has become a stock. -/\ndef usC{i+1} : Cell := {cell(y[5][a])}" for i,(y,a) in enumerate(zip(top,last))]
    def piece(y): return [f".lev {mark(y[3])} {y[2]} {y[1]-1}"]+[f".ink {ink(t)} {m-1}" for t,m in y[4]]
    l=X[-1]; assert l[2]==0
    lists=[f"/-- The string at the gap, and the packets that take words from the run. -/\ndef usO : OneC :=\n  {one_run(c)}",
        f"/-- The run. -/\ndef usN : Nat := {n}\n/-- So many rounds use it up. -/\ndef usR : Nat := {r}\n/-- This much of it is left. -/\ndef usJ : Nat := {j}",
        f"/-- The string behind the run, without its first three cells. -/\ndef usG : List Bool := {bs(G[3:])}",
        f"/-- What is left when the run is used up: it turns the digit behind it into a stock. -/\ndef usQ : SlowC :=\n  ⟨{bs(q[0])}, {prog(q[1])}, {q[2]}, {bs(q[3])}, {bs(q[4])}, {q[5]}, {bs(q[6])}, {lops(q[7])}⟩",
        "/-- The markers of the seven digits, their words (less one), and the inert strings between them. -/"]
    lists+=[f"def usM{i+1} : Mark := {mark(y[3])}\ndef usN{i+1} : Nat := {y[1]-1}" for i,y in enumerate(top+[d])]+[f"def usI{i+1} : List (List Bool × Nat) := [{', '.join(f'({ink(t)}, {m-1})' for t,m in y[4])}]" for i,y in enumerate(top)]
    lists+=cells_+[
        f"/-- The first repeated word is an inert string. -/\ndef usI : List Bool := {bs(I[2][6:])}\ndef usIn : Nat := {I[1]}",
        f"/-- The second one, with the cells in front of it and behind it. -/\ndef usK : List Seg := [.lit (uL ++ (usI ++ {bs(J[3])})), .cop ({bs(J[2])}) 0, .lit ({bs(L[k+2][2])})]\ndef usKn : Nat := {J[1]}",
        "/-- The digits behind the repeated words. -/\ndef usMore : List Piece := ["+", ".join(p for y in X[:-1] for p in piece(y))+"]",
        f"/-- The last digit that is needed: its marker and its words. -/\ndef usLm : Mark := {mark(l[3])}\ndef usLn : Nat := {l[1]}"]
    fix=lambda t:re.sub(r"\bn([a-z])(\d+)\b",r"u\1\2",re.sub(r"\b([im])l(\d+)\b",r"\1u\2",t))
    w2=lambda t:"\n".join(wrap(l) for l in t.split("\n"))
    body=["/-! Strings and programs -/"]+[w2(t) for t in mdef+idef+defs]+["/-! The tape -/"]+[w2(t) for t in lists]
    done='Written by `py/after/gap_tape.py`, `py/after/long_strings.lean`, `py/after/hand_levels.lean` and `py/after/erased_runs.py`; Lean checks every step.  The theorems are in GrownUsed.lean.'
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../lean/GrownUsedCells.lean'),'w') as f: f.write(header(['GrownCounter','GapCopies','LongString'],'A real gap where the packets use up a run of ones',map(fix,body)).replace('WRITTEN',done))
    print(len(top)+1,'digits,',len(X),'digits behind the repeated words')
{'split':split,'write':write,'grown':grown,'segs':segs,'more':more,'last':last,'first':first,'between':between,'levels':levels,'seeds':seeds,'below':below,'answers':answers,'hands':hands,'row':row,'string':string,'seed':seed,'erased':erased,'used_one':used_one,'used_ask':used_ask,'used':used}[sys.argv[1]](*sys.argv[2:])
