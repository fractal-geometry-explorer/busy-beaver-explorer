"""Write lean/Visit.lean (the seven visit rules, the outer loop, nonhalt_of_visits) for a machine of the 1RB1RF pair.

usage: python3 genvis.py MACHINE NAMESPACE > holdouts/MACHINE/lean/Visit.lean"""
import sys
T=sys.argv[1]; NS=sys.argv[2]
rows=T.split('_');tr={}
for i,r in enumerate(rows):
  for b in range(2):
    s=r[3*b:3*b+3]
    tr[(i,b)]=None if s[0]=='-' else (int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65)
B=lambda l:'['+', '.join('true' if x else 'false' for x in l)+']'
def segs(w):
  cells=[int(c) for c in w];n=len(w);p=0;st=1;cnt=0;out=[];left=None
  while True:
    if p==-1: out.append(('exit',cnt,''.join(map(str,cells))));return out
    if p==n:
      assert st==1; out.append(('call',cnt,cells[::-1]));cnt=0;p=n-1;st=2;continue
    wb,d,ns=tr[(st,cells[p])];cells[p]=wb;p+=d;st=ns;cnt+=1
def topcount():
  tape=[0]*20+[1,1,1];p=22;st=2;c=0
  while not (st==1 and p==22):
    wb,d,ns=tr[(st,tape[p])];tape[p]=wb;p+=d;st=ns;c+=1
  assert tape[19:22]==[1,1,1] and not any(tape[:19]),tape
  return c
def initcount():
  tape=[0]*200;p=100;st=0;c=0
  while not (st==1 and tape[p-3:p]==[1,1,1] and not any(tape[:p-3])):
    wb,d,ns=tr[(st,tape[p])];tape[p]=wb;p+=d;st=ns;c+=1
  assert tape[p:p+3]==[1,1,0]
  return c
TC=topcount();IC=initcount()
RULES=[('01','v01'),('000','v000'),('0010','v0010'),('1100','v1100'),('00110','v00110'),('0011100','v0011100'),('11011000110','v11011000110')]
o=[]
o.append(f"""import Machine

/-! # The visit function of {T}

A *visit* of B on a half tape `S` (head on `S 0`, cells to the left untouched) is the run until the head first
steps left of `S 0`; it ends in state C with the half tape `S'` (`Vis S S'`). The seven window rules below are
the only ones the run from blank tape uses (`zvis`); each is checked here against the transition table, for every
half tape behind the window and every tape on the left. `top_step` is the outer loop: with `111` and blank tape on
the left, a visit of `S` with result `S'` is followed, {TC} steps later, by a visit of `0 S'` one cell further left.
So the run from blank tape is the orbit of `S ↦ 0 V(S)` from `S = 11`, and `nonhalt_of_visits` says the machine
never halts if every visit of that orbit ends.
-/

namespace {NS}

open TM

set_option maxRecDepth 100000

/-- A visit of B on `S` ending in state C with `S'`, for any tape `L` on the left. -/
def Vis (S S' : Tape) : Prop :=
  ∃ n, ∀ L : Tape, steps n ⟨L, S, .B⟩ = some ⟨tail L, cons (L 0) S', .C⟩

theorem seq {{a b : Nat}} {{c0 c1 c2 : Config}} (h1 : steps a c0 = some c1) (h2 : steps b c1 = some c2) :
    steps (a + b) c0 = some c2 := TM.steps_seq _ h1 h2
""")
for w,name in RULES:
  sg=segs(w); calls=[s for s in sg if s[0]=='call']; k=len(calls); ex=sg[-1]
  ins=[f"S{i}" for i in range(k+1)]
  hyps=' '.join(f"(h{i} : Vis S{i} S{i+1})" for i in range(k))
  outt=f"app {B([int(c) for c in ex[2]])} S{k if k else 0}"
  doc=f"V({w} S) = {ex[2]} " + ("V("*k)+"S"+(")"*k)
  o.append(f"/-- {doc} -/")
  o.append(f"theorem {name} {{{' '.join(ins)} : Tape}} {hyps} :\n    Vis (app {B([int(c) for c in w])} S0) ({outt}) := by")
  if k==0:
    o.append(f"  exact ⟨{ex[1]}, fun _ => rfl⟩")
  else:
    for i in range(k): o.append(f"  obtain ⟨n{i}, e{i}⟩ := h{i}")
    # chain: seg0 call (cnt), e0, seg1, e1, ..., exit
    tot=' + '.join([f"{calls[0][1]}"]+sum([[f"n{i}", f"{(calls[i+1][1] if i+1<k else ex[1])}"] for i in range(k)],[]))
    o.append(f"  refine ⟨{tot}, fun L => ?_⟩")
    # build nested seq
    expr=None
    # configs at call i: ⟨app rev_i L, S_i, B⟩
    for i in range(k):
      cfg=f"⟨app {B(calls[i][2])} L, S{i}, .B⟩"
      step_in = "rfl" if expr is None else expr
      expr = f"(seq (seq (c1 := {cfg}) {step_in} (e{i} _)) rfl)" if False else None
    # simpler: explicit sequence of haves
    o.pop()
    o.append(f"  refine ⟨{tot}, fun L => ?_⟩")
    o.append(f"  have a0 : steps {calls[0][1]} ⟨L, app {B([int(c) for c in w])} S0, .B⟩ = some ⟨app {B(calls[0][2])} L, S0, .B⟩ := rfl")
    prev="a0"
    for i in range(k):
      nxt = calls[i+1] if i+1<k else ex
      tgt = f"⟨app {B(nxt[2])} L, S{i+1}, .B⟩" if i+1<k else f"⟨tail L, cons (L 0) ({outt}), .C⟩"
      o.append(f"  have b{i} := e{i} (app {B(calls[i][2])} L)")
      o.append(f"  have a{i+1} : steps {nxt[1]} ⟨tail (app {B(calls[i][2])} L), cons ((app {B(calls[i][2])} L) 0) S{i+1}, .C⟩ = some {tgt} := rfl")
      o.append(f"  have c{i} := seq (seq {prev} b{i}) a{i+1}")
      prev=f"c{i}"
    o.append(f"  exact {prev}")
  o.append("")
# top step
o.append(f"""/-- The outer loop: with `111` and blank tape on the left, after a visit of `S` the machine starts a visit of `0 S'`
one cell further left, again with `111` and blank tape on its left. -/
theorem top_step {{S S' : Tape}} (h : Vis S S') :
    ∃ n, {TC} ≤ n ∧ steps n ⟨app [true, true, true] blank, S, .B⟩ = some ⟨app [true, true, true] blank, cons false S', .B⟩ := by
  obtain ⟨n, e⟩ := h
  obtain ⟨X, h2, hX⟩ : ∃ X, steps {TC} ⟨tail (app [true, true, true] blank), cons (app [true, true, true] blank 0) S', .C⟩
      = some ⟨X, cons false S', .B⟩ ∧ X = app [true, true, true] blank :=
    ⟨_, rfl, by funext i; rcases i with _ | _ | _ | _ | i <;> rfl⟩
  rw [hX] at h2
  exact ⟨n + {TC}, by omega, seq (e _) h2⟩

/-- From blank tape the first such visit starts at step {IC}, on `11`. -/
theorem init_top : steps {IC} init = some ⟨app [true, true, true] blank, app [true, true] blank, .B⟩ := by
  obtain ⟨X, Y, h, hX, hY⟩ : ∃ X Y, steps {IC} init = some ⟨X, Y, .B⟩ ∧ X = app [true, true, true] blank ∧
      Y = app [true, true] blank :=
    ⟨_, _, rfl, by funext i; rcases i with _ | _ | _ | _ | i <;> rfl, by funext i; rcases i with _ | _ | _ | i <;> rfl⟩
  rw [hX, hY] at h
  exact h

/-- The half tapes of the top visits of the run from blank tape (as far as the visits end). -/
inductive TopReach : Tape → Prop
  | start : TopReach (app [true, true] blank)
  | next {{S S'}} : TopReach S → Vis S S' → TopReach (cons false S')

theorem reach_unbounded (hv : ∀ S, TopReach S → ∃ S', Vis S S') (k : Nat) :
    ∃ m S, k ≤ m ∧ TopReach S ∧ steps m init = some ⟨app [true, true, true] blank, S, .B⟩ := by
  induction k with
  | zero => exact ⟨{IC}, _, by omega, .start, init_top⟩
  | succ k ih =>
    obtain ⟨m, S, hk, hr, hs⟩ := ih
    obtain ⟨S', hS'⟩ := hv S hr
    obtain ⟨n, hn, e⟩ := top_step hS'
    exact ⟨m + n, _, by omega, .next hr hS', seq hs e⟩

/-- If every visit on the orbit `S ↦ 0 V(S)` from `11` ends, the machine never halts from blank tape. -/
theorem nonhalt_of_visits (hv : ∀ S, TopReach S → ∃ S', Vis S S') : ¬ HaltsFromBlank := by
  apply TM.not_halts_of_forall
  intro n
  obtain ⟨m, S, hk, -, hs⟩ := reach_unbounded hv n
  have e : m = n + (m - n) := by omega
  rw [e] at hs
  exact TM.steps_le _ hs

end {NS}
""")
print('\n'.join(o))
