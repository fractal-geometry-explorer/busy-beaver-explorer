"""Write lean/Bounce.lean: one lemma per bounce of the window of 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC, joining
the region passes of lean/Window.lean (7 December 2026).

A *bounce* enters the window (63 cells right of the seam: G' 28, t 16, I 19) from L in state A or E and leaves it to
L in B or D; on the way the head may go through the window into the block (a *send*, in A or E) any number of times.
For each node (W, m) of window_lean.collect()'s graph, numbered in the graph's order, the lemma

    bounce<i> : ∀ c c', Sends ss c c' → RB m (app win<i> c) (app win<j> c')

says: whatever the block does on each send (RB s c c': entered in s, hands back in B or D as c'), the bounce takes
window W to window W' = win<j>, j the successor node, with the sends ss in order.  Each proof is the chain of region
passes the bounce makes, the passes being the lemmas g<i>, t<i>, i<i> of Window.lean (named as window_lean.py names
them).  Also written, as plain data: bounceMode, bounceSucc, bounceSends (per node), orbitA (from each of the 36 flip
values of t, A-mode) and orbitE (from each of the 18 starting G', E-mode), each orbit the nodes up to the first
repeat.

  python3 py/bounce_lean.py          # rewrites lean/Bounce.lean
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import window_lean as wl
from epochs import GF, I0, T0

SN = 'ABCDEF'


class Log(dict):
    def __init__(s):
        super().__init__(); s.log = []
    def __setitem__(s, k, v):
        s.log.append(k); super().__setitem__(k, v)


def main():
    ts, Gs, passes, graph = wl.collect()
    names = {}; cnt = [0, 0, 0]
    for key in sorted(passes, key=lambda k: (k[0], str(k[1]), k[2], k[3])):
        r = key[0]; names[key] = '%s%d' % (wl.NAMES[r], cnt[r]); cnt[r] += 1
    nodes = list(graph)                    # insertion order of collect()
    idx = {n: i for i, n in enumerate(nodes)}
    G = sorted(set(W[0:28] for W, m in nodes)); Tv = sorted(set(W[28:44] for W, m in nodes))
    Iv = sorted(set(W[44:63] for W, m in nodes))
    gi = {x: i for i, x in enumerate(G)}; ti = {x: i for i, x in enumerate(Tv)}; ii = {x: i for i, x in enumerate(Iv)}
    def parts(W):
        return 'gw%d' % gi[W[0:28]], 'tw%d' % ti[W[28:44]], 'iw%d' % ii[W[44:63]]
    out = [HEAD]
    for x, nm in [(G, 'gw'), (Tv, 'tw'), (Iv, 'iw')]:
        for i, w in enumerate(x):
            out.append('def %s%d : List Bool := %s' % (nm, i, wl.L(w)))
    out.append('')
    for i, (W, m) in enumerate(nodes):
        out.append('def win%d : List Bool := %s ++ %s ++ %s' % ((i,) + parts(W)))
    out.append('')
    succ = []; sends = []; total = 0; finals = []
    for i, (W, m) in enumerate(nodes):
        lg = Log()
        W2, s = wl.wbounce(W, m, lg)
        assert (W2, s) == graph[(W, m)]
        j = idx[(W2, m)]; succ.append(j); sends.append(s)
        # the chain of passes, in order; a 'ret' pass follows each send
        seq = lg.log; total += len(seq)
        last = passes[seq[-1]]; assert seq[-1][0] == 0 and last[0] == 'L'
        qf = SN[last[1]]; assert qf in 'BD'
        finals.append(qf)
        terms = []; nsend = 0
        for k in seq:
            if k[1] == 'ret':
                terms.append('R_snd h%d fun q hq => R_st (%s _ _ q hq)' % (nsend, names[k])); nsend += 1
            else:
                terms.append('R_st (%s _ _)' % names[k])
        assert nsend == len(s)
        a, b, c = parts(W); a2, b2, c2 = parts(W2)
        ss = '[' + ', '.join('.' + x for x in s) + ']'
        lines = ['theorem bounce%d : ∀ c c\', Sends %s c c\' → RB .%s (app win%d c) (app win%d c\') := by' % (i, ss, m, i, j),
                 '  intro c0 c\' h']
        for n in range(len(s)):
            lines.append('  obtain ⟨c%d, h%d, h⟩ := h.uncons' % (n + 1, n))
        lines.append('  have e : c%d = c\' := h.nil_eq' % len(s))
        lines.append('  subst e')
        lines.append('  show RB .%s (app %s (app %s (app %s c0))) (app %s (app %s (app %s c%d)))'
                     % (m, a, b, c, a2, b2, c2, len(s)))
        lines.append('  exact RB_of .%s (.%s rfl) fun L =>' % (qf, 'inl' if qf == 'B' else 'inr'))
        lines.append('    ' + ' <|\n    '.join(terms) + ' <|\n    Reaches.refl _')
        out.append('\n'.join(lines) + '\n')
    # data: the nodes in a binary tree indexed by the bits of the node number (lowest first)
    def tree(ix):
        if len(ix) == 1:
            i = ix[0]; W, m = nodes[i]
            ss = '[' + ', '.join('.' + x for x in sends[i]) + ']'
            return '.leaf ⟨.%s, .%s, %s, win%d, %d⟩' % (m, finals[i], ss, i, succ[i])
        return '.node (%s)\n  (%s)' % (tree(ix[0::2]), tree(ix[1::2]))
    out.append(DATA)
    out.append('/-- The nodes, as a tree indexed by the bits of the node number, lowest bit first. -/')
    out.append('def btree : BTree :=\n  ' + tree(list(range(len(nodes)))))
    out.append('')
    out.append('/-- The number of nodes. -/\ndef nNodes : Nat := %d\n' % len(nodes))
    out.append(ACCESS)
    # the uniform lemma: ranges of node numbers, split in halves; one theorem per range of at most 64
    rng = {}
    def proof(a, b):
        if b - a == 1: return 'good_one %d (bounce%d)' % (a, a)
        m = (a + b) // 2
        return 'good_split %d %d %d (%s) (%s)' % (a, m, b, sub(a, m), sub(m, b))
    def sub(a, b):
        if b - a <= 64: return proof(a, b)
        if (a, b) not in rng:
            rng[(a, b)] = None
            body = proof(a, b)
            out.append('theorem good_%d_%d : ∀ i, %d ≤ i → i < %d → Good i :=\n  %s\n' % (a, b, a, b, body))
        return 'good_%d_%d' % (a, b)
    top = sub(0, len(nodes))
    out.append(BOUNCE_AT % top)
    # orbits
    def orbit(n):
        seen = []; i = idx[n]
        while i not in seen: seen.append(i); i = succ[i]
        p = seen.index(i); return seen[:p], seen[p:]
    def olist(os_):
        return '[' + ',\n  '.join('⟨[%s], [%s]⟩' % (', '.join(map(str, pr)), ', '.join(map(str, cy))) for pr, cy in os_) + ']'
    oa = [orbit((tuple(int(c) for c in GF + t + I0), 'A')) for t in ts]
    oe = [orbit((tuple(int(c) for c in g + T0 + I0), 'E')) for g in Gs]
    out.append('/-- A-mode orbits, one from each of the 36 flip values of t (window GF ++ t ++ I0, t in the sorted order of\n'
               '    the strings): pre-period, then the cycle. -/')
    out.append('def orbitsA : List Orbit := ' + olist(oa))
    out.append('/-- E-mode orbits, one from each of the 18 starting G\' (window G\' ++ T0 ++ I0, G\' sorted). -/')
    out.append('def orbitsE : List Orbit := ' + olist(oe))
    out.append('/-- The first node of each A-orbit: the window GF ++ t ++ I0 for the 36 values of t. -/')
    out.append('def flipT : List (List Bool) := [' + ', '.join(wl.L(tuple(int(c) for c in t)) for t in ts) + ']')
    out.append('/-- The first node of each E-orbit: G\' for the 18 starting phases. -/')
    out.append('def startG : List (List Bool) := [' + ', '.join(wl.L(tuple(int(c) for c in g)) for g in Gs) + ']')
    out.append(FACTS)
    assert all(len(cy) == 81 for _, cy in oa) and all(len(cy) == 243 for _, cy in oe)
    out.append('\nend H154101\n')
    here = os.path.dirname(os.path.abspath(__file__))
    open(os.path.join(here, '..', 'lean', 'Bounce.lean'), 'w').write('\n'.join(out))
    import lean_split; lean_split.split(os.path.join(here, '..', 'lean', 'Bounce.lean'))  # parts under 1 MB
    print('bounce: %d nodes, %d passes in all, %d with sends; %d G\', %d t, %d I parts'
          % (len(nodes), total, sum(1 for s in sends if s), len(G), len(Tv), len(Iv)))


HEAD = '''import Lmode

/-!
# The window's bounces for 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC

Generated by `py/bounce_lean.py`; do not edit by hand.

One lemma per node (W, m) of the window graph (`py/window_lean.py`'s `collect()`, numbered in its order): a
*bounce* enters the window W (63 cells: G' ++ t ++ I) from L in state m (A or E) and hands the head back to L in
B or D with window W' (the successor node's), going through the window into the block once per *send*.  With the
block's behaviour left open (each send is an `RB` fact about the block tape), `bounce<i>` reads

    ∀ c c', Sends ss c c' → RB m (app win<i> c) (app win<j> c')

Each proof chains the region passes of `Window.lean` in the order the bounce makes them.  `bounceMode`,
`bounceExit`, `bounceSucc`, `bounceSends`, `orbitA` and `orbitE` give the graph as plain data.  Kernel only.
-/

set_option maxRecDepth 100000

namespace H154101

open TM

theorem Sends.uncons {s : St} {ss : List St} {c c'' : Tape} (h : Sends (s :: ss) c c'') :
    ∃ c', RB s c c' ∧ Sends ss c' c'' := by
  cases h with
  | cons h1 h2 => exact ⟨_, h1, h2⟩

theorem Sends.nil_eq {c c' : Tape} (h : Sends [] c c') : c = c' := by
  cases h; rfl

theorem R_st {k : Nat} {a b x : Config} (h : steps k a = some b) (h2 : Reaches b x) : Reaches a x :=
  Reaches.trans ⟨k, h⟩ h2

theorem R_snd {s : St} {L c c' : Tape} {x : Config} (h : RB s c c')
    (k : ∀ q : St, (q = .B ∨ q = .D) → Reaches (onL L c' q) x) : Reaches ⟨L, c, s⟩ x := by
  obtain ⟨n, q, hq, h1⟩ := h L
  exact Reaches.trans ⟨n, h1⟩ (k q hq)

theorem RB_of {s : St} {R R' : Tape} (q : St) (hq : q = .B ∨ q = .D)
    (h : ∀ L : Tape, Reaches ⟨L, R, s⟩ (onL L R' q)) : RB s R R' := by
  intro L
  obtain ⟨k, hk⟩ := h L
  exact ⟨k, q, hq, hk⟩

'''

DATA = """/-! ## The graph as data -/

/-- A node: entry mode, exit state, the sends in order, its window, its successor's number. -/
structure BNode where
  mode : St
  exit : St
  sends : List St
  win : List Bool
  succ : Nat

/-- An orbit: the pre-period, then the cycle. -/
structure Orbit where
  pre : List Nat
  cyc : List Nat

/-- A binary tree of nodes. -/
inductive BTree where
  | leaf (n : BNode)
  | node (l r : BTree)

/-- The node at number `i` (bits of `i` lowest first pick the branch). -/
def BTree.get : BTree → Nat → BNode
  | .leaf n, _ => n
  | .node l r, i => cond (i % 2 == 0) (l.get (i / 2)) (r.get (i / 2))
"""

ACCESS = """def bnode (i : Nat) : BNode := btree.get i
/-- Entry state of node `i` (A or E). -/
def bounceMode (i : Nat) : St := (bnode i).mode
/-- The state node `i`'s bounce hands back to L in (B or D). -/
def bounceExit (i : Nat) : St := (bnode i).exit
/-- The sends of node `i`'s bounce, in order. -/
def bounceSends (i : Nat) : List St := (bnode i).sends
/-- The window (63 cells) of node `i`. -/
def wins (i : Nat) : List Bool := (bnode i).win
/-- The successor of node `i`. -/
def bounceSucc (i : Nat) : Nat := (bnode i).succ

/-- Node `i`'s bounce, stated through the data. -/
def Good (i : Nat) : Prop :=
  ∀ c c', Sends (bounceSends i) c c' → RB (bounceMode i) (app (wins i) c) (app (wins (bounceSucc i)) c')

theorem good_one (a : Nat) (h : Good a) : ∀ i, a ≤ i → i < a + 1 → Good i := by
  intro i h1 h2
  have e : i = a := by omega
  subst e; exact h

theorem good_split (a m b : Nat) (h1 : ∀ i, a ≤ i → i < m → Good i) (h2 : ∀ i, m ≤ i → i < b → Good i) :
    ∀ i, a ≤ i → i < b → Good i := by
  intro i ha hb
  rcases Nat.lt_or_ge i m with h | h
  · exact h1 i ha h
  · exact h2 i h hb
"""

BOUNCE_AT = """/-- **Every bounce, by number**: node `i`'s bounce takes window `wins i` to `wins (bounceSucc i)`, entered in
`bounceMode i`, through the sends `bounceSends i`, whatever the block does on each send. -/
theorem bounce_at : ∀ i, i < nNodes → ∀ c c', Sends (bounceSends i) c c' →
    RB (bounceMode i) (app (wins i) c) (app (wins (bounceSucc i)) c') :=
  fun i h => %s i (Nat.zero_le i) h
"""

FACTS = """
/-! ## Orbits and the order of the sends -/

/-- The node of the `k`-th bounce along the orbit. -/
def Orbit.at (o : Orbit) (k : Nat) : Nat :=
  if k < o.pre.length then o.pre.getD k 0 else o.cyc.getD ((k - o.pre.length) % o.cyc.length) 0

/-- Checked by evaluation: the cycle is not empty and each of the first `pre + cyc` bounces leads to the next. -/
def Orbit.ok (o : Orbit) : Bool :=
  !o.cyc.isEmpty && (List.range (o.pre.length + o.cyc.length)).all fun k => bounceSucc (o.at k) == o.at (k + 1)

theorem Orbit.at_period (o : Orbit) (hc : 0 < o.cyc.length) (k : Nat) (hk : o.pre.length ≤ k) :
    o.at (k + o.cyc.length) = o.at k := by
  unfold Orbit.at
  simp only [show ¬ k + o.cyc.length < o.pre.length by omega, show ¬ k < o.pre.length by omega, ↓reduceIte]
  have e : k + o.cyc.length - o.pre.length = (k - o.pre.length) + o.cyc.length := by omega
  rw [e, Nat.add_mod_right]

/-- Along an orbit that checks, the successor of the `k`-th bounce's node is the `k+1`-th's, for every `k`. -/
theorem Orbit.succ_at (o : Orbit) (h : o.ok = true) : ∀ k, bounceSucc (o.at k) = o.at (k + 1) := by
  simp only [Orbit.ok, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨hc, h⟩ := h
  have hc' : 0 < o.cyc.length := by
    cases hh : o.cyc with
    | nil => rw [hh] at hc; simp at hc
    | cons _ _ => simp
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < o.pre.length + o.cyc.length
    · exact h k hk
    · have e : k = (k - o.cyc.length) + o.cyc.length := by omega
      rw [e, Nat.add_right_comm, o.at_period hc' _ (by omega), o.at_period hc' _ (by omega)]
      exact ih _ (by omega)

/-- Every node's sends are all in A or all in E. -/
def sendsUniform : Bool :=
  (List.range nNodes).all fun i => (bounceSends i).all (· == .A) || (bounceSends i).all (· == .E)

/-- An orbit in mode `m` (A or E, `m'` the other): every node is in mode m, the pre-period sends only in m, the cycle
only in m'.  So along the orbit no m'-send comes before the last m-send. -/
def Orbit.order (m m' : St) (o : Orbit) : Bool :=
  (o.pre ++ o.cyc).all (fun i => bounceMode i == m && decide (i < nNodes)) &&
  o.pre.all (fun i => (bounceSends i).all (· == m)) && o.cyc.all (fun i => (bounceSends i).all (· == m'))

def orbitsChecked : Bool :=
  orbitsA.all (fun o => o.ok && o.order .A .E && o.cyc.length == 81) &&
  orbitsE.all (fun o => o.ok && o.order .E .A && o.cyc.length == 243) &&
  orbitsA.length == 36 && orbitsE.length == 18 &&
  (orbitsA.zip flipT).all (fun p => wins (p.1.at 0) == [false, true, true, false, true, true, false, false, true, true, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, true, true] ++ p.2 ++ [false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false]) &&
  (orbitsE.zip startG).all (fun p => wins (p.1.at 0) == p.2 ++ [false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true] ++ [false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false])

theorem sendsUniform_eq : sendsUniform = true := by decide +kernel
theorem orbitsChecked_eq : orbitsChecked = true := by decide +kernel

/-- (1) Every bounce's sends are all A-sends or all E-sends. -/
theorem sends_uniform : ∀ i, i < nNodes → (∀ s ∈ bounceSends i, s = .A) ∨ (∀ s ∈ bounceSends i, s = .E) := by
  intro i hi
  have h := sendsUniform_eq
  simp only [sendsUniform, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  exact h i hi

private theorem orbits_parts :
    (∀ o ∈ orbitsA, o.ok = true ∧ o.order .A .E = true ∧ o.cyc.length = 81) ∧
    (∀ o ∈ orbitsE, o.ok = true ∧ o.order .E .A = true ∧ o.cyc.length = 243) := by
  have h := orbitsChecked_eq
  simp only [orbitsChecked, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact ⟨fun o ho => ⟨(h.1.1.1.1.1 o ho).1.1, (h.1.1.1.1.1 o ho).1.2, (h.1.1.1.1.1 o ho).2⟩,
    fun o ho => ⟨(h.1.1.1.1.2 o ho).1.1, (h.1.1.1.1.2 o ho).1.2, (h.1.1.1.1.2 o ho).2⟩⟩

theorem getD_mem : ∀ (l : List Nat) (k : Nat), k < l.length → l.getD k 0 ∈ l
  | a :: l, 0, _ => by simp
  | a :: l, k + 1, h => by
    simp only [List.getD_cons_succ]
    exact List.mem_cons_of_mem _ (getD_mem l k (by simp at h; omega))

theorem Orbit.at_pre (o : Orbit) (k : Nat) (hk : k < o.pre.length) : o.at k ∈ o.pre := by
  unfold Orbit.at; simp only [hk, ↓reduceIte]; exact getD_mem _ _ hk

theorem Orbit.at_cyc (o : Orbit) (hc : 0 < o.cyc.length) (k : Nat) (hk : o.pre.length ≤ k) : o.at k ∈ o.cyc := by
  unfold Orbit.at; simp only [show ¬ k < o.pre.length by omega, ↓reduceIte]; exact getD_mem _ _ (Nat.mod_lt _ hc)

theorem Orbit.order_spec {m m' : St} {o : Orbit} (h : o.order m m' = true) (hc : 0 < o.cyc.length) :
    (∀ k, bounceMode (o.at k) = m) ∧ (∀ k, k < o.pre.length → ∀ s ∈ bounceSends (o.at k), s = m) ∧
    (∀ k, o.pre.length ≤ k → ∀ s ∈ bounceSends (o.at k), s = m') ∧ (∀ k, o.at k < nNodes) := by
  simp only [Orbit.order, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hin : ∀ k, o.at k ∈ o.pre ++ o.cyc := fun k => by
    by_cases hk : k < o.pre.length
    · exact List.mem_append_left _ (o.at_pre k hk)
    · exact List.mem_append_right _ (o.at_cyc hc k (by omega))
  exact ⟨fun k => (h1 _ (hin k)).1, fun k hk => h2 _ (o.at_pre k hk), fun k hk => h3 _ (o.at_cyc hc k hk),
    fun k => (h1 _ (hin k)).2⟩

/-- What an orbit in mode `m` (the other mode `m'`) gives: bounce `k` along it leads to bounce `k + 1`, every bounce is
entered in `m`, the pre-period's sends are all in `m` and the cycle's (length `n`) all in `m'`; every node is a
node of the graph. -/
def OrbitFacts (m m' : St) (n : Nat) (o : Orbit) : Prop :=
  (∀ k, bounceSucc (o.at k) = o.at (k + 1)) ∧ o.cyc.length = n ∧ (∀ k, bounceMode (o.at k) = m) ∧
  (∀ k, k < o.pre.length → ∀ s ∈ bounceSends (o.at k), s = m) ∧
  (∀ k, o.pre.length ≤ k → ∀ s ∈ bounceSends (o.at k), s = m') ∧ (∀ k, o.at k < nNodes)

theorem orbit_facts {m m' : St} {n : Nat} {o : Orbit} (hn : 0 < n)
    (h : o.ok = true ∧ o.order m m' = true ∧ o.cyc.length = n) : OrbitFacts m m' n o :=
  have hc : 0 < o.cyc.length := h.2.2 ▸ hn
  ⟨o.succ_at h.1, h.2.2, (Orbit.order_spec h.2.1 hc).1, (Orbit.order_spec h.2.1 hc).2.1,
    (Orbit.order_spec h.2.1 hc).2.2.1, (Orbit.order_spec h.2.1 hc).2.2.2⟩

/-- (2) The 36 A-orbits: cycle 81, all A, A-sends only in the pre-period and E-sends only in the cycle. -/
theorem orbitsA_facts : ∀ o ∈ orbitsA, OrbitFacts .A .E 81 o :=
  fun o ho => orbit_facts (by decide) (orbits_parts.1 o ho)

/-- (2) The 18 E-orbits: cycle 243, all E, E-sends only in the pre-period and A-sends only in the cycle. -/
theorem orbitsE_facts : ∀ o ∈ orbitsE, OrbitFacts .E .A 243 o :=
  fun o ho => orbit_facts (by decide) (orbits_parts.2 o ho)
"""

if __name__ == '__main__':
    main()
