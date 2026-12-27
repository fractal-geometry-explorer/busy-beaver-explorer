import Window

/-!
# Windows of the cascade on packed streams, eight cells at a time (machine-independent)

The same file is in the folders of the four F08 machines with the `111110` block
(`1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA`, `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA`,
`1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA`, `1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB`).

`Window.lean` passes a list of events through one cell at a time.  Here four events are packed into a byte and a
table with an entry for every (state of eight cells, byte) does eight cells and four events at once.

* `stage`: eight cells are fed the stream again and again until they are back to their bits.  If that takes `r`
  rounds, `r` copies of the stream turn into the output and nothing else changes (`stage_ok`).
* `stages`: several blocks of eight cells, one after the other (`stages_ok`).
* `drains`: the rest of the word is fed the last stream `N` times, and every time nothing leaves the word.
* `packed_quiet`: if all that succeeds, nothing leaves the word in the first `3 · R · N` sweeps, `R` the product
  of the rounds.

The table and the packing are not proved correct: the check itself compares every entry of the table and every
case of the packing with the definitions (`tabOk`, `emitOk`), and the theorems use only that the check succeeded.
Everything here is checked by Lean's kernel; the per-machine files evaluate it with compiled code.
-/

namespace XS

/-! ## Packing -/

def dev (x : UInt32) : Ev := if x &&& 3 = 0 then .P false else if x &&& 3 = 1 then .P true else .F

def cod : Ev → UInt32
  | .P false => 0
  | .P true => 1
  | .F => 2

/-- The first `c` events packed in `x`, two bits each, lowest first. -/
def decN : Nat → UInt32 → List Ev
  | 0, _ => []
  | c + 1, x => dev x :: decN c (x >>> 2)

/-- The bits of eight cells, lowest first. -/
def dc (s : UInt32) : List Bool :=
  [s &&& 1 != 0, s &&& 2 != 0, s &&& 4 != 0, s &&& 8 != 0, s &&& 16 != 0, s &&& 32 != 0, s &&& 64 != 0, s &&& 128 != 0]

def encEv : List Ev → UInt32
  | [] => 0
  | e :: t => cod e ||| (encEv t <<< 2)

def encB : List Bool → UInt32
  | [] => 0
  | b :: t => (if b then (1 : UInt32) else 0) ||| (encB t <<< 1)

/-- Entry for the state `s` and the byte `b`: the packed output, its length (from bit 8), the new state (from
bit 16). -/
def entry (s b : UInt32) : UInt32 :=
  let r := run (dc s) (decN 4 b)
  encEv r.2 ||| (UInt32.ofNat r.2.length <<< 8) ||| (encB r.1 <<< 16)

def mkTab : Array UInt32 := Array.ofFn (n := 65536) fun i => entry (UInt32.ofNat (i.val / 256)) (UInt32.ofNat (i.val % 256))

def allB (N : Nat) (p : UInt32 → Bool) : Bool := (List.range N).all fun n => p (UInt32.ofNat n)

theorem allB_spec {N : Nat} {p : UInt32 → Bool} (h : allB N p = true) (x : UInt32) (hx : x.toNat < N) :
    p x = true := by
  have := List.all_eq_true.mp h x.toNat (List.mem_range.mpr hx)
  rwa [UInt32.ofNat_toNat] at this

/-- The entry of the table. -/
@[inline] def tab (T : Array UInt32) (s b : UInt32) : UInt32 := T.getD ((s <<< 8) ||| b).toNat 0

@[inline] def eo (e : UInt32) : UInt32 := e &&& 255
@[inline] def ec (e : UInt32) : UInt32 := (e >>> 8) &&& 7
@[inline] def es (e : UInt32) : UInt32 := e >>> 16

def tabOk (T : Array UInt32) : Bool :=
  allB 256 fun s => allB 256 fun b =>
    let e := tab T s b
    decide (run (dc s) (decN 4 b) = (dc (es e), decN (ec e).toNat (eo e))) && decide ((es e).toNat < 256) &&
      decide ((ec e).toNat < 5) && decide ((eo e).toNat < 4 ^ (ec e).toNat)

/-- `cnt` packed events `acc` with `c` more events `o` behind them. -/
@[inline] def join (acc cnt o : UInt32) : UInt32 := acc ||| (o <<< (2 * cnt))

def emitOk : Bool :=
  allB 4 fun cnt => allB (4 ^ cnt.toNat) fun acc => allB 5 fun c => allB (4 ^ c.toNat) fun o =>
    let A := join acc cnt o
    if 4 ≤ cnt + c then
      decide (decN cnt.toNat acc ++ decN c.toNat o = decN 4 A.toUInt8.toUInt32 ++ decN (cnt + c - 4).toNat (A >>> 8)) &&
        decide ((cnt + c - 4).toNat < 4) && decide ((A >>> 8).toNat < 4 ^ (cnt + c - 4).toNat)
    else
      decide (decN cnt.toNat acc ++ decN c.toNat o = decN (cnt + c).toNat A) &&
        decide ((cnt + c).toNat < 4) && decide (A.toNat < 4 ^ (cnt + c).toNat)

/-! ## A writer -/

/-- Full bytes, and `cnt < 4` packed events that do not fill a byte yet. -/
structure Wr where
  out : ByteArray
  acc : UInt32
  cnt : UInt32

def bytesEv (a : ByteArray) : List Ev := a.data.toList.flatMap fun b => decN 4 b.toUInt32

/-- The events written. -/
def Wr.evs (w : Wr) : List Ev := bytesEv w.out ++ decN w.cnt.toNat w.acc

def Wr.good (w : Wr) : Prop := w.cnt.toNat < 4 ∧ w.acc.toNat < 4 ^ w.cnt.toNat

def Wr.emit (w : Wr) (o c : UInt32) : Wr :=
  let A := join w.acc w.cnt o
  if 4 ≤ w.cnt + c then ⟨w.out.push A.toUInt8, A >>> 8, w.cnt + c - 4⟩ else ⟨w.out, A, w.cnt + c⟩

theorem bytesEv_push (a : ByteArray) (b : UInt8) : bytesEv (a.push b) = bytesEv a ++ decN 4 b.toUInt32 := by
  simp [bytesEv, ByteArray.push]

theorem emit_ok (hE : emitOk = true) {w : Wr} (hw : w.good) {o c : UInt32} (hc : c.toNat < 5)
    (ho : o.toNat < 4 ^ c.toNat) : (w.emit o c).good ∧ (w.emit o c).evs = w.evs ++ decN c.toNat o := by
  have h := allB_spec (allB_spec (allB_spec (allB_spec hE w.cnt hw.1) w.acc hw.2) c hc) o ho
  simp only [Wr.emit]
  split at h
  · next hge =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [ite_eq_left hge]
    exact ⟨⟨h.1.2, h.2⟩, by simp only [Wr.evs, bytesEv_push, List.append_assoc, h.1.1]⟩
  · next hlt =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [ite_eq_right hlt]
    exact ⟨⟨h.1.2, h.2⟩, by simp only [Wr.evs, List.append_assoc, h.1.1]⟩

/-! ## A stream through eight cells -/

/-- The last `k` bytes of `a` through eight cells in state `s`. -/
def go (T : Array UInt32) (a : ByteArray) : Nat → UInt32 → ByteArray → UInt32 → UInt32 → UInt32 × Wr
  | 0, s, out, acc, cnt => (s, ⟨out, acc, cnt⟩)
  | k + 1, s, out, acc, cnt =>
    let e := tab T s (a.get! (a.size - (k + 1))).toUInt32
    let A := join acc cnt (eo e)
    let c := cnt + ec e
    if 4 ≤ c then go T a k (es e) (out.push A.toUInt8) (A >>> 8) (c - 4) else go T a k (es e) out A c

theorem go_succ (T : Array UInt32) (a : ByteArray) (k : Nat) (s : UInt32) (w : Wr) :
    go T a (k + 1) s w.out w.acc w.cnt =
      let e := tab T s (a.get! (a.size - (k + 1))).toUInt32
      let w' := w.emit (eo e) (ec e)
      go T a k (es e) w'.out w'.acc w'.cnt := by
  simp only [go, Wr.emit]
  split <;> rfl

theorem drop_step (a : ByteArray) (k : Nat) (h : k + 1 ≤ a.size) :
    a.data.toList.drop (a.size - (k + 1)) = a.get! (a.size - (k + 1)) :: a.data.toList.drop (a.size - k) := by
  have hl : a.data.toList.length = a.size := Array.length_toList
  have h1 : a.size - (k + 1) < a.data.toList.length := by omega
  rw [List.drop_eq_getElem_cons h1, show a.size - (k + 1) + 1 = a.size - k by omega]
  congr 1
  have h2 : a.size - (k + 1) < a.data.size := by rwa [Array.length_toList] at h1
  show _ = a.data[a.size - (k + 1)]!
  rw [getElem!_pos a.data _ h2]; rfl

theorem go_ok {T : Array UInt32} (hT : tabOk T = true) (hE : emitOk = true) (a : ByteArray) :
    ∀ (k : Nat) (s : UInt32) (w : Wr), k ≤ a.size → s.toNat < 256 → w.good →
      let r := go T a k s w.out w.acc w.cnt
      let o := run (dc s) ((a.data.toList.drop (a.size - k)).flatMap fun b => decN 4 b.toUInt32)
      r.1.toNat < 256 ∧ r.2.good ∧ dc r.1 = o.1 ∧ r.2.evs = w.evs ++ o.2
  | 0, s, w, _, hs, hw => by
    have : a.data.toList.drop (a.size - 0) = [] := by
      apply List.drop_eq_nil_of_le; rw [Array.length_toList]; exact Nat.le_refl _
    simp only [go, this, List.flatMap_nil, run, List.append_nil]
    exact ⟨hs, hw, trivial, trivial⟩
  | k + 1, s, w, hk, hs, hw => by
    have hb : (a.get! (a.size - (k + 1))).toUInt32.toNat < 256 := by
      simpa using (a.get! (a.size - (k + 1))).toNat_lt
    have h := allB_spec (allB_spec hT s hs) _ hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨g1, g2⟩ := emit_ok hE hw h3 h4
    have ih := go_ok hT hE a k _ _ (by omega) h2 g1
    simp only [go_succ, drop_step a k hk, List.flatMap_cons, run_append, h1]
    obtain ⟨i1, i2, i3, i4⟩ := ih
    exact ⟨i1, i2, i3, by rw [i4, g2, List.append_assoc]⟩

/-- A packed stream: whole bytes and at most three more events. -/
structure Str where
  a : ByteArray
  tl : List Ev

def Str.evs (W : Str) : List Ev := bytesEv W.a ++ W.tl

def Wr.str (w : Wr) : Str := ⟨w.out, decN w.cnt.toNat w.acc⟩

theorem Wr.str_evs (w : Wr) : w.str.evs = w.evs := rfl

def codOk : Bool := [Ev.F, .P false, .P true].all fun e => decide (decN 1 (cod e) = [e] ∧ (cod e).toNat < 4)

/-- Write events one by one. -/
def Wr.emits (w : Wr) : List Ev → Wr
  | [] => w
  | e :: u => (w.emit (cod e) 1).emits u

theorem emits_ok (hE : emitOk = true) : ∀ (u : List Ev) (w : Wr), w.good →
    (w.emits u).good ∧ (w.emits u).evs = w.evs ++ u
  | [], w, hw => ⟨hw, by simp [Wr.emits]⟩
  | e :: u, w, hw => by
    have hc : decN 1 (cod e) = [e] ∧ (cod e).toNat < 4 := by
      cases e with
      | F => decide
      | P b => cases b <;> decide
    obtain ⟨h1, h2⟩ := emit_ok hE (o := cod e) (c := 1) hw (by decide) hc.2
    obtain ⟨h3, h4⟩ := emits_ok hE u _ h1
    refine ⟨h3, ?_⟩
    simp only [Wr.emits]
    rw [h4, h2, show (1 : UInt32).toNat = 1 from rfl, hc.1, List.append_assoc]; rfl

/-- The whole stream once through eight cells; `none` if the new state cannot be packed. -/
def pass (T : Array UInt32) (W : Str) (s : UInt32) (w : Wr) : Option (UInt32 × Wr) :=
  let r := go T W.a W.a.size s w.out w.acc w.cnt
  let q := run (dc r.1) W.tl
  let s' := encB q.1
  if dc s' = q.1 ∧ s'.toNat < 256 then some (s', r.2.emits q.2) else none

theorem pass_ok {T : Array UInt32} (hT : tabOk T = true) (hE : emitOk = true) {W : Str} {s s' : UInt32} {w w' : Wr}
    (hs : s.toNat < 256) (hw : w.good) (h : pass T W s w = some (s', w')) :
    s'.toNat < 256 ∧ w'.good ∧ run (dc s) W.evs = (dc s', (run (dc s) W.evs).2) ∧
      w'.evs = w.evs ++ (run (dc s) W.evs).2 := by
  simp only [pass] at h
  split at h
  · next hq =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨g1, g2, g3, g4⟩ := go_ok hT hE W.a W.a.size s w (Nat.le_refl _) hs hw
    simp only [Nat.sub_self, List.drop_zero] at g3 g4
    obtain ⟨e1, e2⟩ := emits_ok hE (run (dc (go T W.a W.a.size s w.out w.acc w.cnt).1) W.tl).2 _ g2
    refine ⟨hq.2, e1, ?_, ?_⟩
    · rw [hq.1, g3]; simp only [Str.evs, run_append, bytesEv]
    · rw [e2, g4, g3]; simp only [Str.evs, run_append, bytesEv, List.append_assoc]
  · cases h

/-- Rounds until the cells are back to the state `s0`; the stream that came out and the number of rounds. -/
def rounds (T : Array UInt32) (W : Str) (s0 : UInt32) : Nat → Nat → UInt32 → Wr → Option (Str × Nat)
  | 0, _, _, _ => none
  | f + 1, r, s, w =>
    match pass T W s w with
    | none => none
    | some (s', w') => if s' = s0 then some (w'.str, r + 1) else rounds T W s0 f (r + 1) s' w'

theorem rep_succ' (r : Nat) (u : List Ev) : rep (r + 1) u = rep r u ++ u := by
  rw [rep_add, rep_one]

theorem rounds_ok {T : Array UInt32} (hT : tabOk T = true) (hE : emitOk = true) {W : Str} {s0 : UInt32} :
    ∀ (f r : Nat) (s : UInt32) (w : Wr) {V : Str} {R : Nat}, s.toNat < 256 → w.good →
      run (dc s0) (rep r W.evs) = (dc s, w.evs) → rounds T W s0 f r s w = some (V, R) →
      run (dc s0) (rep R W.evs) = (dc s0, V.evs)
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | f + 1, r, s, w, V, R, hs, hw, hr, h => by
    simp only [rounds] at h
    split at h
    · cases h
    · next s' w' hp =>
      obtain ⟨p1, p2, p3, p4⟩ := pass_ok hT hE hs hw hp
      have hr' : run (dc s0) (rep (r + 1) W.evs) = (dc s', w'.evs) := by
        rw [rep_succ', run_append, hr, p4]
        simp only [Prod.mk.injEq, and_true]
        exact congrArg Prod.fst p3
      split at h
      · next hs0 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hr', hs0]; rfl
      · exact rounds_ok hT hE f (r + 1) s' w' p1 p2 hr' h

/-- An empty writer with room for `c` bytes. -/
def Wr.empty (c : Nat) : Wr := ⟨ByteArray.emptyWithCapacity c, 0, 0⟩

theorem empty_ok (c : Nat) : (Wr.empty c).good ∧ (Wr.empty c).evs = [] := 
  ⟨⟨by show 0 < 4; omega, by show 0 < 4 ^ 0; omega⟩, rfl⟩

def stage (T : Array UInt32) (Z : List Bool) (W : Str) : Option (Str × Nat) :=
  let s := encB Z
  if dc s = Z ∧ s.toNat < 256 then rounds T W s 256 0 s (Wr.empty (2 * W.a.size + 64)) else none

theorem stage_ok {T : Array UInt32} (hT : tabOk T = true) (hE : emitOk = true) {Z : List Bool} {W V : Str} {R : Nat}
    (h : stage T Z W = some (V, R)) : run Z (rep R W.evs) = (Z, V.evs) := by
  simp only [stage] at h
  split at h
  · next hs =>
    have := rounds_ok hT hE 256 0 _ _ hs.2 (empty_ok _).1
      (by rw [(empty_ok _).2]; rfl) h
    rwa [hs.1] at this
  · cases h

/-! ## Several stages -/

theorem run_rep {Z : List Bool} {u v : List Ev} (h : run Z u = (Z, v)) : ∀ k, run Z (rep k u) = (Z, rep k v)
  | 0 => by cases Z <;> rfl
  | k + 1 => by
    show run Z (u ++ rep k u) = _
    rw [run_append, h]; simp only [run_rep h k]; rfl

/-- `j` blocks of eight cells; the rounds are multiplied. -/
def stages (T : Array UInt32) : Nat → List Bool → Str → Nat → Option (Str × List Bool × Nat)
  | 0, Z, W, R => some (W, Z, R)
  | j + 1, Z, W, R =>
    match stage T (Z.take 8) W with
    | none => none
    | some (V, r) => stages T j (Z.drop 8) V (R * r)

/-- The outcome of `stages`: the whole word fed `n · R` copies of the stream lets out what its rest `Zr` lets out of
`n · R0` copies of the last stream. -/
theorem stages_ok {T : Array UInt32} (hT : tabOk T = true) (hE : emitOk = true) :
    ∀ (j : Nat) (Z : List Bool) (W : Str) (R0 : Nat) {V : Str} {Zr : List Bool} {R : Nat},
      stages T j Z W R0 = some (V, Zr, R) →
      ∃ q, R = R0 * q ∧ ∀ n, (run Z (rep (n * q) W.evs)).2 = (run Zr (rep n V.evs)).2
  | 0, Z, W, R0, V, Zr, R, h => by
    simp only [stages, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨1, by omega, fun n => by rw [Nat.mul_one]⟩
  | j + 1, Z, W, R0, V, Zr, R, h => by
    simp only [stages] at h
    split at h
    · cases h
    · next V1 r hs =>
      obtain ⟨q, hq, hn⟩ := stages_ok hT hE j _ _ _ h
      refine ⟨q * r, by rw [hq, Nat.mul_assoc, Nat.mul_comm r q], fun n => ?_⟩
      rw [← hn n, ← List.take_append_drop 8 Z, run_split, ← Nat.mul_assoc, rep_mul,
        run_rep (stage_ok hT hE hs), List.take_append_drop]

/-! ## The rest of the word -/

/-- `run`, cell by cell and tail-recursive: the new cells are accumulated reversed. -/
def runC : List Bool → List Ev → List Bool → List Bool × List Ev
  | [], u, acc => (acc.reverse, u)
  | x :: t, u, acc =>
    let r := crun x u
    runC t r.2 (r.1 :: acc)

theorem runC_eq : ∀ (Z : List Bool) (u : List Ev) (acc : List Bool),
    runC Z u acc = (acc.reverse ++ (run Z u).1, (run Z u).2)
  | [], u, acc => by simp [runC, run_nil_out]
  | x :: t, u, acc => by simp [runC, runC_eq t, run_cons]

/-- The stream once through the blocks `ss` and then the rest `Z`: the new bits and what leaves. -/
def drain (T : Array UInt32) : List UInt32 → List Bool → Str → Option (List UInt32 × List Bool × List Ev)
  | [], Z, W =>
    let r := runC Z W.evs []
    some ([], r.1, r.2)
  | s :: ss, Z, W =>
    if s.toNat < 256 then
      match pass T W s (Wr.empty (W.a.size / 3 + 64)) with
      | none => none
      | some (s', w) =>
        match drain T ss Z w.str with
        | none => none
        | some (ss', Z', o) => some (s' :: ss', Z', o)
    else none

def wordOf (ss : List UInt32) (Z : List Bool) : List Bool := ss.flatMap dc ++ Z

theorem run_split_full : ∀ (Zp Zr : List Bool) (u : List Ev),
    run (Zp ++ Zr) u = ((run Zp u).1 ++ (run Zr (run Zp u).2).1, (run Zr (run Zp u).2).2)
  | [], Zr, u => by rw [run_nil_out]; rfl
  | x :: t, Zr, u => by
    rw [List.cons_append, run_cons, run_cons, run_split_full t Zr]; rfl

theorem drain_ok {T : Array UInt32} (hT : tabOk T = true) (hE : emitOk = true) :
    ∀ (ss : List UInt32) (Z : List Bool) (W : Str) {ss' : List UInt32} {Z' : List Bool} {o : List Ev},
      drain T ss Z W = some (ss', Z', o) → run (wordOf ss Z) W.evs = (wordOf ss' Z', o)
  | [], Z, W, ss', Z', o, h => by
    simp only [drain, runC_eq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [wordOf]
  | s :: ss, Z, W, ss', Z', o, h => by
    simp only [drain] at h
    split at h
    · next hs =>
      split at h
      · cases h
      · next s1 w hp =>
        obtain ⟨-, -, p3, p4⟩ := pass_ok hT hE hs (empty_ok _).1 hp
        rw [(empty_ok _).2, List.nil_append] at p4
        split at h
        · cases h
        · next ss1 Z1 o1 hd =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have ih := drain_ok hT hE ss Z w.str hd
          rw [Wr.str_evs, p4] at ih
          have e1 : wordOf (s :: ss) Z = dc s ++ wordOf ss Z := by simp [wordOf]
          have e2 : wordOf (s1 :: ss1) Z1 = dc s1 ++ wordOf ss1 Z1 := by simp [wordOf]
          rw [e1, run_split_full, ih, p3, e2]
    · cases h

/-- `N` rounds through the rest of the word, nothing leaving it. -/
def drains (T : Array UInt32) (W : Str) : Nat → List UInt32 → List Bool → Bool
  | 0, _, _ => true
  | N + 1, ss, Z =>
    match drain T ss Z W with
    | some (ss', Z', []) => drains T W N ss' Z'
    | _ => false

theorem drains_ok {T : Array UInt32} (hT : tabOk T = true) (hE : emitOk = true) {W : Str} :
    ∀ (N : Nat) (ss : List UInt32) (Z : List Bool), drains T W N ss Z = true →
      (run (wordOf ss Z) (rep N W.evs)).2 = []
  | 0, ss, Z, _ => by show (run (wordOf ss Z) []).2 = []; cases wordOf ss Z <;> rfl
  | N + 1, ss, Z, h => by
    simp only [drains] at h
    split at h
    · next ss' Z' hd =>
      show (run (wordOf ss Z) (W.evs ++ rep N W.evs)).2 = []
      rw [run_append, drain_ok hT hE ss Z W hd, List.nil_append]
      exact drains_ok hT hE N ss' Z' h
    · cases h

/-- The first `j` blocks of eight cells of a word. -/
def blocks : Nat → List Bool → List UInt32
  | 0, _ => []
  | j + 1, Z => encB (Z.take 8) :: blocks j (Z.drop 8)

/-! ## The check -/

/-- What the per-machine files evaluate: `m` blocks of eight cells by `stages`, then `N` rounds through the rest
of the word, whose first `D` blocks are also packed.  The answer is the number of rounds of the first stream. -/
def packed (n m D N : Nat) (Z : List Bool) : Nat :=
  let T := mkTab
  if tabOk T && emitOk then
    match stages T m Z ⟨ByteArray.empty, evs n 3⟩ 1 with
    | none => 0
    | some (V, Zr, R) =>
      let ss := blocks D Zr
      let Z' := Zr.drop (8 * D)
      if wordOf ss Z' = Zr && drains T V N ss Z' then N * R else 0
  else 0

/-- **Quiet over a packed window.** Nothing leaves the word during the first `3 · packed` sweeps. -/
theorem packed_quiet (n m D N : Nat) (Z : List Bool) :
    ∀ k, k ≤ 3 * packed n m D N Z → (run Z (evs n k)).2 = [] := by
  intro k hk
  have h0 : (run Z (evs n (3 * 0))).2 = [] := by show (run Z []).2 = []; cases Z <;> rfl
  apply evs_quiet_le n _ hk
  simp only [packed]
  split
  · next hc =>
    simp only [Bool.and_eq_true] at hc
    split
    · exact h0
    · next V Zr R hs =>
      obtain ⟨q, hq, hn⟩ := stages_ok hc.1 hc.2 _ _ _ _ hs
      split
      · next hd =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
        have := drains_ok hc.1 hc.2 _ _ _ hd.2
        rw [hd.1, ← hn N] at this
        rw [evs_rep, hq, Nat.one_mul]
        exact this
      · exact h0
  · exact h0

end XS
