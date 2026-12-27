"""The right end can halt: a bit sequence that refutes `EndSafe` of lean/EndReduce.lean (README.md, "The right end can halt").

usage (from the repository root):
  python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/endhalt.py check     # the bits against all six machines
  python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/endhalt.py write     # lean/EndHalt.lean of the trio
  python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/endhalt.py defects   # the rules of the defects D and T

`BITS` was found by c/endbeam.cpp.  It holds one parity bit per round trip for the tail model of endlayer.py, from the tail `2$`.
`witness` turns it into the inputs of the system of EndReduce.lean (one state, first or second slot, per visit, from the first
right end of that file) and solves for a bulk word that delivers these inputs.  The bulk is a running XOR, so its last letter
is linear over F2 in the starting letters.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from endlayer import END, MACHINES, Model, fmt, split, table, tok2cells  # noqa: E402

BITS = '011101111001110111011111111111011100101101000001110101110001101000010010110111001111110101010'
# index in MACHINES: slot states and exit state of a visit, state of the leftward sweep, first right end, Lean namespace
TRIO = {0: ('EA', 'C', 'B', '1011', 'H76942'), 5: ('BC', 'E', 'D', '10100101', 'H54866'),
        4: ('BC', 'E', 'D', '10100101', 'H139962')}


def follow(M, bits):
    """The tail model from 2$ under `bits`: (number of round trips, tail) of the halt, or None."""
    t = ((2, END),)
    for n, x in enumerate(bits + '-'):
        U = M.G(t)
        if U == 'HALT':
            return n, t
        if isinstance(U, str):
            raise SystemExit(U)
        if x != '-':
            t = split(U, int(x))
    return None


def letters(s):
    """The letters (s: 1, c: 0) in front of a right end, and the rest."""
    out, i = [], 0
    while s[i:i + 4] in ('1010', '0010'):
        out.append(int(s[i] == '0'))
        i += 4
    return out, s[i:]


def visit(k, u, c):
    """One visit (`Visit u c` of EndReduce.lean): the next right end, or None on a halt."""
    slots, ex = TRIO[k][:2]
    T, t = table(MACHINES[k]), [0, 1, 1, 1, 1, 0] + [int(z) for z in u]
    h, q = 4, ord(slots[0 if c else 1]) - 65
    while h >= 0:
        if h == len(t):
            t.append(0)
        a = T[q, t[h]]
        if a is None:
            return None
        t[h], h, q = a[0], h + a[1], a[2]
    assert q == ord(ex) - 65 and t[:5] == [0, 1 - c, 0, 1, 0]
    return ''.join(map(str, t[5:])).rstrip('0')


def inputs(k):
    """The visits' inputs from the first right end to the halt."""
    start, seen = [(TRIO[k][3], '')], set()
    while not any(letters(u)[1] == '1' for u, _ in start):         # '1' is the tail 2$
        nxt = []
        for u, cs in start:
            for c in (0, 1):
                v = visit(k, u, c)
                if letters(v)[1] not in seen:
                    seen.add(letters(v)[1])
                    nxt.append((v, cs + str(c)))
        start = nxt
    u, cs = next(x for x in start if letters(x[0])[1] == '1')
    M, t = Model(MACHINES[k]), ((2, END),)
    for y in BITS + '-':
        lt, rest = letters(tok2cells(t)[2:].rstrip('0'))
        lu, rest2 = letters(u)
        assert rest == rest2
        c = (1 + sum(lt) + sum(lu)) % 2                             # the tail is entered in the first slot
        cs, u, g = cs + str(c), visit(k, u, c), M.G(t)
        if u is None:
            assert g == 'HALT'
            return cs
        t = split(g, int(y))
    raise SystemExit('no halt')


def bulk(cs):
    """The shortest bulk word (s: 1, c: 0) whose last letter after round trip t is cs[t]."""
    T = len(cs)
    for n in range(2, T + 3):
        prev = [1 << n] * (T + 1)                                   # letter 0 is the carry, always 1; bit n is the constant
        for i in range(n):
            z = [1 << i]
            for t in range(1, T + 1):
                z.append(z[-1] ^ prev[t])
            prev = z
        piv = {}
        for t in range(T):
            e = prev[t + 1] ^ (int(cs[t]) << n)
            for b, r in piv.items():
                if e >> b & 1:
                    e ^= r
            if e == 1 << n:
                break
            if e:
                b = (e & ((1 << n) - 1)).bit_length() - 1
                for b2 in piv:
                    if piv[b2] >> b & 1:
                        piv[b2] ^= e
                piv[b] = e
        else:
            return [piv[b] >> n & 1 if b in piv else 0 for b in range(n)]


def run(k, w):
    """Steps to the halt of the machine itself on the tape `K w u0`, and the cells it uses on both sides of the head."""
    left = [1, 1] + [x for z in w for x in ([0, 1, 1, 1] if z else [1, 1, 1, 1])]
    pad = 2000
    t = [0] * pad + left + [0] + [int(z) for z in TRIO[k][3]] + [0] * pad
    h = lo = hi = h0 = pad + len(left)
    T, q, n = table(MACHINES[k]), ord(TRIO[k][2]) - 65, 0
    while (a := T[q, t[h]]) is not None:
        t[h], h, q, n = a[0], h + a[1], a[2], n + 1
        lo, hi = min(lo, h), max(hi, h)
    return n, max(0, h0 - lo - len(left)) + 5, max(0, hi - h0 - len(TRIO[k][3])) + 5


LEAN = """import EndReduce

/-!
# The right end can halt: `EndSafe` is false

Generated by `py/endhalt.py write` in the folder of 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---; do not edit by hand.

`EndReduce.lean` proves that {m} never halts if `EndSafe` holds: no bit sequence from the bulk makes the visits to the
right end halt.  Here:

* `not_endSafe`: there is such a sequence (`bits`, {t} visits from `u0`), so `EndSafe` is false (kernel only).
* `halts_with_bulk`: the machine itself halts from the checkpoint `K bulk u0`, whose bulk of {n} letters delivers these bits,
  after {s} steps (`native_decide`).  The run from blank tape passes the checkpoint `K [s, s] u0`, with the same right end.

This says nothing about the run from blank tape itself.  It shows that a proof that it never halts has to use what its bulk
delivers. -/

namespace {ns}

open TM

/-- The result of one visit as a function: `none` if it does not have the form of `Visit`. -/
def visitF (fuel pad : Nat) (u : List Bool) (c : Bool) : Option (List Bool) :=
  match MR.lrun trans fuel 0 sL (true :: false :: (u ++ List.replicate pad false)) (stOf c) with
  | some (.exL _ r .{ex}) => if r = false :: (imgL c ++ r.drop 5) then some (r.drop 5) else none
  | _ => none

theorem visitF_ok {{fuel pad : Nat}} {{u u' : List Bool}} {{c : Bool}} (h : visitF fuel pad u c = some u') : Visit u c u' := by
  simp only [visitF] at h
  split at h
  · rename_i n r hr
    split at h
    · rename_i e
      cases h
      exact ⟨fuel, pad, n, by rw [hr, ← e]⟩
    · cases h
  · cases h

/-- Drop the blank cells at the end. -/
def trim (u : List Bool) : List Bool := (u.reverse.dropWhile (· == false)).reverse

/-- Visits one after another. -/
def walk (fuel pad : Nat) : List Bool → List Bool → Option (List Bool)
  | [], u => some u
  | c :: cs, u => (visitF fuel pad u c).bind (walk fuel pad cs)

theorem walk_ok {{fuel pad : Nat}} : ∀ (cs : List Bool) {{u u' : List Bool}}, Reach u → walk fuel pad cs u = some u' → Reach u'
  | [], _, _, h, e => by cases e; exact h
  | c :: cs, u, u', h, e => by
    simp only [walk, Option.bind_eq_some_iff] at e
    obtain ⟨v, hv, e⟩ := e
    exact walk_ok cs (Reach.next c h (visitF_ok hv)) e

/-- A bounded run that halts keeps halting with more fuel and more cells; one that leaves on the left keeps leaving. -/
theorem lrun_more {{f acc : Nat}} {{l r : List Bool}} {{q : St}} (x : List Bool) (k : Nat) :
    (MR.lrun trans f acc l r q = some .halt → MR.lrun trans (f + k) acc l (r ++ x) q = some .halt) ∧
    (∀ n r' q', MR.lrun trans f acc l r q = some (.exL n r' q') →
      MR.lrun trans (f + k) acc l (r ++ x) q = some (.exL n (r' ++ x) q')) := by
  induction f generalizing acc l r q with
  | zero => cases r <;> simp [MR.lrun]
  | succ f ih =>
    cases r with
    | nil => simp [MR.lrun]
    | cons a r =>
      rw [show f + 1 + k = f + k + 1 by omega]
      simp only [MR.lrun, List.cons_append]
      split
      · simp
      · exact ih
      · cases l with
        | nil => simp
        | cons b l' => exact ih

/-- A visit that halts in a bounded run has no other result. -/
theorem no_visit {{fuel pad : Nat}} {{u : List Bool}} {{c : Bool}}
    (h : MR.lrun trans fuel 0 sL (true :: false :: (u ++ List.replicate pad false)) (stOf c) = some .halt) (u' : List Bool) :
    ¬ Visit u c u' := by
  rintro ⟨f, p, n, hv⟩
  have h1 := (lrun_more (List.replicate p false) f).1 h
  have h2 := (lrun_more (List.replicate pad false) fuel).2 _ _ _ hv
  simp only [List.cons_append, List.append_assoc, List.replicate_append_replicate] at h1 h2
  rw [Nat.add_comm p pad, Nat.add_comm f fuel, h1] at h2
  cases h2

/-- The inputs (`true`: the head arrives in {e}). -/
def bits : List Bool := {bits}

/-- The input of the last visit. -/
def lastBit : Bool := {last}

/-- The bits lead to a visit that halts. -/
def haltsAfter : Bool :=
  match walk {fuel} 16 bits u0 with
  | some u => (MR.lrun trans {fuel} 0 sL (true :: false :: (u ++ List.replicate 16 false)) (stOf lastBit) matches some .halt)
  | none => false

set_option maxRecDepth 100000 in
theorem haltsAfter_eq : haltsAfter = true := by decide +kernel

/-- **`EndSafe` is false.** -/
theorem not_endSafe : ¬ EndSafe := by
  intro hE
  have h := haltsAfter_eq
  unfold haltsAfter at h
  split at h
  · rename_i u hu
    split at h
    · rename_i hh
      obtain ⟨u', hv⟩ := hE u (walk_ok bits Reach.init hu) lastBit
      exact no_visit hh u' hv
    · cases h
  · cases h

/-- A bulk that delivers the bits (`true`: the letter s). -/
def bulk : List Bool := {bulk}

/-- The cells left of the head in `K w u`, nearest first. -/
def leftCells : List Bool → List Bool → List Bool
  | [], l => l
  | z :: w, l => leftCells w (letL z ++ l)

theorem leftCells_eq (w : List Bool) : ∀ (l : List Bool) (X : Tape), lets w (app l X) = app (leftCells w l) X := by
  induction w with
  | nil => intro l X; rfl
  | cons z w ih => intro l X; simp only [lets, leftCells, app_app]; exact ih _ _

/-- **With another bulk the machine halts.**  Same left end and same right end `u0` as on the run from blank tape. -/
theorem halts_with_bulk : TM.Halts trans (K bulk u0) := by
  have h : (MR.lrun trans {big} 0 (leftCells bulk [true, true] ++ List.replicate {pl} false)
      (false :: (u0 ++ List.replicate {pr} false)) .{sw} matches some .halt) = true := by native_decide
  split at h
  · rename_i hh
    have := MR.lrun_sound trans _ 0 _ _ _ _ hh blank blank
    simp only [app_cons, ← app_app, MR.app_replicate_false_blank] at this
    have e : K bulk u0 = ⟨app (leftCells bulk [true, true]) blank, cons false (app u0 blank), .{sw}⟩ := by
      rw [← leftCells_eq]; rfl
    rw [e]; exact this
  · cases h

end {ns}
"""


def boollist(xs):
    rows = ['true' if int(x) else 'false' for x in xs]
    return '[' + ',\n    '.join(', '.join(rows[i:i + 16]) for i in range(0, len(rows), 16)) + ']'


def write():
    for k, (slots, ex, sw, _, ns) in TRIO.items():
        cs = inputs(k)
        w = bulk(cs)
        n, pl, pr = run(k, w)
        text = LEAN.format(m=MACHINES[k], ns=ns, ex=ex, sw=sw, e=slots[0], t=len(cs), n=len(w), s=f'{n:,}', fuel=20000,
                           bits=boollist(cs[:-1]), last='true' if cs[-1] == '1' else 'false', bulk=boollist(w), big=n + 10,
                           pl=pl, pr=pr)
        path = os.path.join(HERE, '..', '..', MACHINES[k], 'lean', 'EndHalt.lean')
        with open(path, 'w') as f:
            f.write(text)
        print(MACHINES[k], 'visits', len(cs), 'bulk', ''.join('cs'[z] for z in w), 'steps', n)


# ---------------------------------------------------------------- the defects
WORDS = {'c': (1, 0, 1, 0), 's': (0, 0, 1, 0), 'D': (1, 0), 'T': (1, 0, 1), 'd': (0, 0), 't': (0, 0, 1)}


def act(k, word, c):
    """Input c on a word whose right side is never read except by clean arrivals: (cells after, outputs), or None if the
    run needs cells of the right side in another way."""
    T, (E, A), ex = table(MACHINES[k]), [ord(x) - 65 for x in TRIO[k][0]], ord(TRIO[k][1]) - 65
    t = [0, 1, 1, 1, 1, 0] + [z for x in word for z in WORDS[x]]
    h, q, out = 4, E if c else A, ''
    while h >= 0:
        n = len(t)
        if h == n - 2 and q in (E, A) and t[h - 4:] == [0, 1, 1, 1, 1, 0]:
            b = int(q == E)
            out += 'AE'[b]
            t[h - 4:] = [0, 1 - b, 0, 1, 0]
            h, q = h - 5, ex
            continue
        if h == n:
            return None
        a = T[q, t[h]]
        if a is None:
            return 'halt', out
        t[h], h, q = a[0], h + a[1], a[2]
    assert q == ex and t[:5] == [0, 1 - c, 0, 1, 0]
    return tuple(t[5:]), out


def spell(cells):
    """The cells as a word with the fewest defects."""
    best = {len(cells): (0, '')}
    for i in range(len(cells) - 1, -1, -1):
        opts = [(best[i + len(p)][0] + {'s': 0, 'c': 0, 'D': 10, 'T': 10}.get(x, 11), x + best[i + len(p)][1]) for x, p in WORDS.items()
                if cells[i:i + len(p)] == p and i + len(p) in best]
        if opts:
            best[i] = min(opts)
    return best[0][1] if 0 in best else '?'


def defects(depth=5):
    for k in TRIO:
        print(MACHINES[k])
        for p in 'DT':
            for c in (1, 0):
                todo = ['']
                while todo:
                    x = todo.pop(0)
                    r = act(k, p + x, c)
                    if r is None:
                        todo += [x + z for z in 'sc'] if len(x) < depth else []
                    else:
                        print(f"  {p} {x or '.':6} input {'AE'[c]}: {spell(r[0]) if r[0] != 'halt' else 'halt':10} passes on {r[1] or 'nothing'}")


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'check'
    if cmd == 'check':
        for name in MACHINES:
            n, t = follow(Model(name), BITS)
            print(f'{name}: halts after {n} round trips, tail {fmt(t)}')
    elif cmd == 'write':
        write()
    elif cmd == 'defects':
        defects()
    else:
        raise SystemExit(__doc__)
