#!/usr/bin/env python3
"""Make ASharp.lean from DeepMind's proof of 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---.

Usage: make_asharp.py <cryptids checkout> > <cryptids>/BusyBeaver/Lead1/ASharp.lean
A♯ is the machine with F0 = 0RB split into F0 = 0RG, G0 = 1LC, G1 undefined. The body is DeepMind's
text with Fin 6 -> Fin 7, the new table, and halting witnesses that also record state F.
"""
import sys
SRC = "BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBHHH/Proof.lean"
HEADER = "/-!\n# A♯: DeepMind's proof of `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---`, rerun on a 7-state variant\n\nWritten for busy-beaver-explorer. The body is DeepMind's `IsSegmentedCryptid` proof for\n`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` (google-deepmind/cryptids), unchanged except that the\nmachine is A♯, which splits the transition F0 = 0RB into F0 = 0RG, G0 = 1LC, G1 undefined, and\nthat halting witnesses also record the state `F`. The added theorem `halt_only_F` shows that A♯\nonly halts in state `F`, so the original machine never reads F0 with a 1 to its right.\n-/"
TAIL = "/-! ## A♯ halts only in state `F` (busy-beaver-explorer addition) -/\n\ntheorem inv_halt_only_F : ∀ (n : ℕ) (c c' : Cfg (Fin 2) (Fin 7)), Inv c →\n    multiStep target_tm c n = some c' → (step target_tm c').isNone → c'.q = some Q_F := by\n  intro n\n  induction n using Nat.strong_induction_on with\n  | _ n ih =>\n  intro c c' hc hn hstop\n  obtain ⟨d, ⟨k, hk0, hk⟩, hd⟩ := inv_cryptid_closed c hc\n  by_cases hlt : n < k\n  · exfalso\n    have h1 := multiStep_eq_none_of_isNone hn hstop (d := k - n) (by omega)\n    rw [show n + (k - n) = k by omega, hk] at h1\n    nomatch h1\n  · obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, by omega⟩\n    rw [multiStep_add, hk, Option.bind_some] at hn\n    rcases hd with hinv | ⟨hdstop, hdq⟩\n    · exact ih r (by omega) d c' hinv hn hstop\n    · cases r with\n      | zero =>\n        rw [multiStep_zero] at hn\n        cases hn\n        exact hdq\n      | succ r =>\n        rw [multiStep_of_step_eq_none (Option.isNone_iff_eq_none.mp hdstop)] at hn\n        nomatch hn\n\n/-- Every halting configuration that A♯ reaches from the blank tape is in state `F`:\nA♯ never reads `1` in its added state `G`. -/\ntheorem halt_only_F (n : ℕ) (c : Cfg (Fin 2) (Fin 7))\n    (h : multiStep target_tm (init []) n = some c) (hstop : (step target_tm c).isNone) :\n    c.q = some Q_F := by\n  obtain ⟨c0, ⟨k, hk0, hk⟩, hinv⟩ := init_inv_mode0\n  by_cases hlt : n < k\n  · exfalso\n    have h1 := multiStep_eq_none_of_isNone h hstop (d := k - n) (by omega)\n    rw [show n + (k - n) = k by omega, hk] at h1\n    nomatch h1\n  · obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, by omega⟩\n    rw [multiStep_add, hk, Option.bind_some] at h\n    exact inv_halt_only_F r c0 c hinv h hstop\n\nend BusyBeaver.Lead1.ASharp\n"
src = open(sys.argv[1].rstrip("/") + "/" + SRC).read()
s = src[:src.index("/-! ## `IsSegmentedCryptid` Witness Packaging -/")]
i = s.index("/-!\n# Busy Beaver Machine"); j = s.index("-/", i) + 2
s = s[:i] + HEADER + s[j:]
s = s.replace("namespace BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBHHH", "namespace BusyBeaver.Lead1.ASharp")
s = s.replace("Fin 6", "Fin 7")
old = "  | 5, 0 => some (some 1, Stmt.write 0 Dir.right)\n  | 5, 1 => none\n"
assert old in s
s = s.replace(old, old.replace("some (some 1, Stmt.write 0", "some (some 6, Stmt.write 0")
              + "  | 6, 0 => some (some 2, Stmt.write 1 Dir.left)\n  | 6, 1 => none\n")
s = s.replace("(step target_tm cfg).isNone", "HaltF cfg").replace("(step target_tm c').isNone", "HaltF c'")
s = s.replace("theorem qb_1011_halts", "/-- Halting, and in state `F` (not in the added state `G`). -/\n"
              "def HaltF (c : Cfg (Fin 2) (Fin 7)) : Prop := (step target_tm c).isNone ∧ c.q = some Q_F\n\n"
              "theorem qb_1011_halts", 1)
old = "  · simp only [step, append_cons, append_nil, Turing.ListBlank.head_cons, zDh]; rfl"
assert old in s
s = s.replace(old, "  · refine ⟨?_, rfl⟩\n    simp only [step, append_cons, append_nil, Turing.ListBlank.head_cons, zDh]; rfl")
s = s.replace("-- BEGIN TRUSTED DEFINITIONS (DO NOT MODIFY)",
              "-- Machine A♯ (busy-beaver-explorer): F0 split as F0 = 0RG, G0 = 1LC, G1 undefined.")
sys.stdout.write(s + TAIL)
