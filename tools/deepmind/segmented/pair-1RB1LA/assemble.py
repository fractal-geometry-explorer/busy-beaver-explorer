#!/usr/bin/env python3
"""Assemble SegPair1RB1LA.lean from DeepMind's Proof.lean for 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---
(cryptids commit 6718bbb) and the files in parts/.

    python3 assemble.py /path/to/cryptids/BusyBeaver/BB6/Accelerations/SegmentedReduction/\
        M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBHHH/Proof.lean SegPair1RB1LA.lean

Lines 50-675 of Proof.lean (definitions and the machine lemmas up to the invariant) and the halting
lemmas qb_1011_halts, mode2_overflow_halts are copied unchanged; parts/tpl_b.lean and parts/tpl_c.lean
are DeepMind's step lemmas restated with explicit targets; parts/shared.lean is the map `next`."""
import os, sys, re
HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'parts')
def part(n): return open(os.path.join(HERE, n)).read()
P = sys.argv[1]; OUT = sys.argv[2]
L = open(P).read().split('\n')
def lines(a, b): return '\n'.join(L[a-1:b])
assert L[50].startswith('open scoped BusyBeaver.ProofKit'), L[50]
assert L[327].startswith('/-! ## Micro-Step Scan'), L[327]
assert L[674].strip() == '' or True
common = lines(50, 327)
tpl_a = lines(328, 675)
assert L[675].startswith('/-! ## Inductive Invariant'), L[675]
i0 = next(i for i, l in enumerate(L) if l.startswith('theorem qb_1011_halts'))
i1 = next(i for i, l in enumerate(L) if l.startswith('/-! ## Mode 0 Step'))
tpl_halt = '\n'.join(L[i0:i1])
tpl = tpl_a + '\n' + part('tpl_b.lean') + tpl_halt + '\n' + part('tpl_c.lean')
TA = """def target_tm : Machine (Fin 2) (Fin 6)
  | 0, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 0, 1 => some (some 0, Stmt.write 1 Dir.left)
  | 1, 0 => some (some 2, Stmt.write 1 Dir.left)
  | 1, 1 => some (some 3, Stmt.write 1 Dir.right)
  | 2, 0 => some (some 0, Stmt.write 1 Dir.left)
  | 2, 1 => some (some 2, Stmt.write 0 Dir.left)
  | 3, 0 => some (some 4, Stmt.write 1 Dir.right)
  | 3, 1 => some (some 1, Stmt.write 0 Dir.right)
  | 4, 0 => some (some 1, Stmt.write 1 Dir.right)
  | 4, 1 => some (some 5, Stmt.write 0 Dir.right)
  | 5, 0 => F0
  | 5, 1 => none
"""
FA = "some (some 1, Stmt.write 0 Dir.right)"
FB = "some (some 2, Stmt.write 1 Dir.right)"
head = part('head.lean')
out = [head, common, part('shared.lean')]
for ns, f0, name in (('A', FA, '1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---'), ('B', FB, '1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---')):
    out.append('/-! # Machine %s: `%s` -/\n\nnamespace %s\n\n/-- Transition function for `%s` (DeepMind\'s `target_tm`). -/\n' % (ns, name, ns, name)
               + TA.replace('F0', f0) + '\n' + tpl + '\nend %s\n' % ns)
out.append(part('final.lean'))
out.append('end BusyBeaver.SegPair_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF\n')
open(OUT, 'w').write('\n'.join(out))
