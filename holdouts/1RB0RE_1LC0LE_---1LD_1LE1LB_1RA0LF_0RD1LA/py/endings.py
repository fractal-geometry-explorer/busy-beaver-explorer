"""The endings of the phases as a calculation on the few numbers at the left: writes lean/EndTable.lean.
usage: python3 endings.py | diff - ../lean/EndTable.lean      (1 s)

What stands far to the right is only counted: X is the pair (a, b) for a + b j passes of the head.  Entries: a number c;
('B', c) = 6 (2 j + 3) + c; ('N', c) = 5 j + c; ('W', 1) = 6^k, ('W', 2) = 6^(2 j), ('W', 3) = 6^j; 'F' = 5^(2 j + 2).
`step` is `stp` of lean/Endings.lean, which is proved there; this file only finds the rows."""



class Stuck(Exception):pass
def isn(x):return isinstance(x,int)
def bump(l,k,right):
    if not l:
        if right: raise Stuck('bump X')
        return [k]
    a=l[0]
    if isn(a): return [a+k]+l[1:]
    if a[0]=='B': return [('B',a[1]+k)]+l[1:]
    if a[0]=='N': return [('N',a[1]+k)]+l[1:]
    if a=='F' and len(l)>1 and l[1]==5: return [5+k,'F']+l[2:]
    if a[0]=='W' and len(l)>1 and l[1]==6: return [6+k,a]+l[2:]
    raise Stuck('bump token')
def norm(l,side):
    # explicit 6 stands before W on the head side; explicit 5 behind F
    l=list(l);ch=True
    while ch:
        ch=False
        for i in range(len(l)-1):
            if not isn(l[i]) and l[i][0]=='W' and l[i+1]==6: l[i],l[i+1]=6,l[i];ch=True
            if l[i]==5 and l[i+1]=='F': l[i],l[i+1]='F',5;ch=True
    return l
def step(q,l,p,X):
    l=norm(l,0);p=norm(p,1)
    if q=='C' and 'F' in l:
        i=0
        while i<len(l) and l[i]==6:i+=1
        if i>=1 and l[i]=='F' and p and (isn(p[0]) or p[0][0]=='N'):
            c=p[0] if isn(p[0]) else p[0][1]
            if not isn(p[0]): raise Stuck('second N')
            return 'C',[6]*(i+1)+[('W',3)]+l[i+1:],[('N',c+5)]+p[1:],X
    if q=='A':
        if not p:
            if not l or l[0]!=1 or len(l)<2: raise Stuck('X')
            t=l[1]
            if t=='F': return 'A',[1,6]+l[2:],[('W',2),6],(X[0]+1,X[1]+1)
            if isn(t) and t>=2: return 'C',[t-1]+l[2:],[4],(X[0]+1,X[1])
            if not isn(t) and t[0]=='B': return 'C',[('B',t[1]-1)]+l[2:],[4],(X[0]+1,X[1])
            raise Stuck('X top')
        a=p[0]
        if isn(a) and a>0:
            if isn(l[0]) if l else True: return 'A',[1]+bump(l,a-1,0),p[1:],X
            if a==1: return 'A',[1]+l,p[1:],X
            raise Stuck('A')
        if isn(a):
            if len(p)<2: raise Stuck('0X')
            b=p[1]
            if b==0: return 'C',bump(l,1,0),bump(p[2:],1,1),X
            if isn(b): return 'E',bump(l,1,0),[0,b-1]+p[2:],X
            if b=='F' and len(p)>2 and p[2]==5: return 'E',bump(l,1,0),[0,4,'F']+p[3:],X
            if b!='F' and b[0]=='B': return 'E',bump(l,1,0),[0,('B',b[1]-1)]+p[2:],X
            raise Stuck('0 token')
        if l and l[0]==1: return 'A',[1,a]+l[1:],p[1:],X
        raise Stuck('A token')
    m=l[0] if l else 0
    r=l[1:]
    if q=='C':
        if isn(m):
            if m==0:return None
            if m==1:return 'E',r,bump(p,2,1),X
            if m==2:return 'C',r,bump(p,3,1),X
            if m==3:return 'E',bump(r,2,0),[0]+bump(p,1,1),X
            if m==4:return 'A',bump(r,1,0),[1]+bump(p,2,1),X
            if m==5:
                if r and r[0]!='F' and not isn(r[0]) and r[0][0]=='W' and p and p[0]==4: return 'C',[5]+r[1:],[4,r[0]]+p[1:],X
                return 'E',bump(r,1,0),[0,0,0]+bump(p,2,1),X
            if m==6:return 'E',bump(r,1,0),[0]*5+bump(p,1,1),X
            return 'C',[m-6]+r,[4]+bump(p,1,1),X
        if m!='F' and m[0]=='B': # u=2j+3 : 4 :: 5^(2j+2) :: p+1
            return 'C',[m[1]]+r,[4,'F']+bump(p,1,1),X
        raise Stuck('C token')
    if isn(m):
        if m==0:return 'A',bump(r,1,0),p,X
        if m==1:return 'A',bump(r,1,0),bump(p,1,1),X
        if m==2:return 'E',bump(r,1,0),[0,0]+p,X
        return 'A',[m-2]+r,[1]+p,X
    if m!='F' and m[0]=='B' and m[1]>=3: return 'A',[('B',m[1]-2)]+r,[1]+p,X
    raise Stuck('E token')
HOME=[0,0,0,6,4,5]
def run(X0,maxn=3000,show=False):
    q,l,p,X='E',[1],HOME+X0,(0,0)
    for i in range(maxn):
        if show: print(i,q,l,p,X)
        try: s=step(q,l,p,X)
        except Stuck as e: return 'STUCK %s at %d: %s %s | %s X%s'%(e,i,q,l,p,X)
        if s is None:return 'HALT'
        q,l,p,X=s
        if q=='E' and l==[1] and p[:6]==HOME: 
            yield_=norm(p[6:],1)
            return i+1,yield_,X
    return 'long'
W=('W',1)
def ctx():
    yield 'rebuild',[]
    for sp in ([4],[4,4]):
        for i in range(3): yield 'sep %s %d'%(sp,i),sp+[6]*i
def it(x):
    if x=='F':return '.F'
    if isinstance(x,int):return f'.n {x}'
    if x[0]=='W':return {1:'.Wk',2:'.W2',3:'.Wj'}[x[1]]
    return f'.{x[0]} {x[1]}'
def row(o):
    name,bar,res,c,w6,(st,l,(a,b))=o
    sp=[] if name=='rebuild' else eval(name[4:name.index(']')+1])+[6]*int(name[-1])
    pre=([6]*w6+[W] if sp else [])+sp+[0,0,('B',c)]+([6,10] if bar else [])
    return '([%s], [%s], %d, %d)'%(', '.join(map(it,pre)),', '.join(map(it,l)),a,b)

if __name__=='__main__':
    tot=0;out=[]
    for name,sp in ctx():
        for bar in ([],[6,10]):
            for res in range(12):
                for c in range(12+res,200,12):
                    for w6 in range(2,12):
                        pre=([6]*w6+[W] if sp else [])+sp+[0,0,('B',c)]+bar
                        o=run(pre)
                        if not isinstance(o,str) or not sp: break
                    if not isinstance(o,str): break
                else: raise SystemExit(f'no row for {name} {bar} {res}: {o}')
                tot+=1; out.append((name,bool(bar),res,c,w6,o))
    print('''import Endings

/-!
# The table of endings

Written by `py/endings.py`; every row is one evaluation of `play`, checked by the kernel (`table`).  A row `(l, p, a, b)`
says: from the visit with the list `l` the head comes to the visit with the list `p` in `a + b j` passes over what stands
behind.  `phase` puts the rows together: from a rebuild, or from the end of a build phase with separator 4 or 4 4 and
0, 1 or 2 words left, in front of any list `X` or of a barrier `6 10` and `X`, every block of N ≥ 72 ones is covered.
-/

namespace H39050.Endings

open TM Lists Fast Phases

def rows : List (List It × List It × Nat × Nat) := [''')
    print('  '+',\n  '.join(map(row,out))+']')
    print('''
set_option maxRecDepth 1000000 in
/-- Every row, by the kernel. -/
theorem table : ∀ e ∈ rows, play 900 e.1 = some e.2 := by decide +kernel

/-- What stands in front of the two empty blocks: nothing, or words, a separator and the words left over. -/
inductive Front where
  | rebuild | ends (four2 : Bool) (i : Nat)

def Front.its (h : Nat) : Front → List It
  | .rebuild => []
  | .ends d i => ns h 6 ++ .Wk :: ((if d then [.n 4, .n 4] else [.n 4]) ++ ns i 6)

/-- The same as numbers, with K words. -/
def Front.list (K : Nat) : Front → List Nat
  | .rebuild => []
  | .ends d i => w K ++ ((if d then [4, 4] else [4]) ++ w i)

def bar (b : Bool) : List It := if b then [.n 6, .n 10] else []
def barL (b : Bool) : List Nat := if b then [6, 10] else []

def begins (f : Front) (b : Bool) (h c : Nat) : List It := f.its h ++ .n 0 :: .n 0 :: .B c :: bar b

def fronts : List Front := [.rebuild, .ends false 0, .ends false 1, .ends false 2, .ends true 0, .ends true 1, .ends true 2]

/-- The row for a front, a barrier or none, and a remainder mod 12; the numbers in it are small. -/
def fits (f : Front) (b : Bool) (s : Nat) : Option (List It × List It × Nat × Nat) → Bool
  | none => false
  | some e => (List.range 5).any fun h => (List.range 5).any fun q =>
      e.1 == begins f b h (12 * q + s) && decide (e.2.2.1 ≤ 15) && decide (e.2.2.2 ≤ 1)

theorem all_rows : ∀ i < 7, ∀ b : Bool, ∀ s < 12,
    fits (fronts.getD i .rebuild) b s rows[24 * i + (if b then 12 else 0) + s]? = true := by decide +kernel

theorem row_of {f : Front} (hf : f ∈ fronts) (b : Bool) {s : Nat} (hs : s < 12) : ∃ e ∈ rows, fits f b s (some e) = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hf
  have h := all_rows i hi b s hs
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h
  cases he : rows[24 * i + (if b then 12 else 0) + s]? with
  | none => rw [he] at h; cases h
  | some e => rw [he] at h; exact ⟨e, List.mem_of_getElem? he, h⟩

theorem den_append (j k : Nat) (t : List Nat) (l m : List It) : den j k 0 t (l ++ m) = den j k 0 (den j k 0 t m) l := by
  induction l with
  | nil => rfl
  | cons a s ih => simp only [List.cons_append, den, ih]

theorem begins_den (j k h c : Nat) (f : Front) (b : Bool) (t : List Nat) :
    den j k 0 t (begins f b h c) = f.list (h + k) ++ 0 :: 0 :: (6 * (2 * j + 3) + c) :: (barL b ++ t) := by
  have e : den j k 0 t (bar b) = barL b ++ t := by cases b <;> rfl
  rw [begins, den_append]
  simp only [den, e, It.den, List.cons_append, List.nil_append]
  cases f with
  | rebuild => rfl
  | ends d i =>
    simp only [Front.its, Front.list]
    rw [den_ns]
    simp only [den, It.den]
    rw [den_append, show ns i 6 = ns i 6 ++ [] by simp, den_ns,
      show w (h + k) = List.replicate h 6 ++ List.replicate k 6 from List.replicate_append_replicate.symm]
    cases d <;> simp only [den, w, List.append_assoc] <;> rfl

/-- **Every ending.** N ≥ 72 ones after two empty blocks, behind one of the seven fronts with K ≥ 4 words, in front of any list
`X` or of a barrier and `X`: the next visit of the left end is given by a row of the table, after at most N/12 + 14 passes. -/
theorem phase {f : Front} (hf : f ∈ fronts) (b : Bool) {N K : Nat} (hN : 72 ≤ N) (hK : 4 ≤ K) {X : Nat → List Nat} {M : Nat}
    (hX : Far X M) (hM : N / 12 + 14 ≤ M) :
    ∃ e ∈ rows, ∃ j k, den j k 0 (X 0) e.1 = f.list K ++ 0 :: 0 :: N :: (barL b ++ X 0) ∧ e.2.2.1 + e.2.2.2 * j ≤ N / 12 + 14 ∧
      Gos (home (f.list K ++ 0 :: 0 :: N :: (barL b ++ X 0))) (home (den j k 0 (X (e.2.2.1 + e.2.2.2 * j)) e.2.1)) := by
  obtain ⟨e, he, h⟩ := row_of hf b (s := (N - 18) % 12) (by omega)
  obtain ⟨h0, hh, h⟩ := List.any_eq_true.1 h
  obtain ⟨q, hq, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_range] at h hh hq
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have ed : den ((N - 18) / 12 - q) (K - h0) 0 (X 0) e.1 = f.list K ++ 0 :: 0 :: N :: (barL b ++ X 0) := by
    rw [h1, begins_den, show h0 + (K - h0) = K by omega,
      show 6 * (2 * ((N - 18) / 12 - q) + 3) + (12 * q + (N - 18) % 12) = N by omega]
  have hc : e.2.2.1 + e.2.2.2 * ((N - 18) / 12 - q) ≤ N / 12 + 14 := by
    have : e.2.2.2 * ((N - 18) / 12 - q) ≤ 1 * ((N - 18) / 12 - q) := Nat.mul_le_mul_right _ h3
    omega
  refine ⟨e, he, (N - 18) / 12 - q, K - h0, ed, hc, ?_⟩
  rw [← ed]
  exact ending hX (table e he) (Nat.le_trans hc hM)

/-- The most useful case: behind the ones stands a list of words with any separators, C words at its far end, and any `r`. -/
theorem phase_lev {f : Front} (hf : f ∈ fronts) (b : Bool) {N K C : Nat} (hN : 72 ≤ N) (hK : 4 ≤ K) (hC : N / 12 + 14 ≤ C)
    (s : List (Nat × Nat)) (d : Nat) (r : List Nat) :
    ∃ e ∈ rows, ∃ j k, Gos (home (f.list K ++ 0 :: 0 :: N :: (barL b ++ lev s C (d :: r))))
      (home (den j k 0 (lev s (C - (e.2.2.1 + e.2.2.2 * j)) ((d + 5 * (e.2.2.1 + e.2.2.2 * j)) :: r)) e.2.1)) := by
  have ⟨e, he, j, k, _, _, h⟩ := phase hf b hN hK (far_lev s C (d :: r)) hC
  refine ⟨e, he, j, k, ?_⟩
  simpa only [bump, hd, List.tail_cons, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.add_comm (5 * _) d] using h

end H39050.Endings''')

