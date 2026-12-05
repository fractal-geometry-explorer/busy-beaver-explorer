"""Tests of tools/tqs (Quick_Sim with an independent checking kernel).

* kernel arithmetic: power sums and series sums against brute force;
* kernel moves (macro, chain) against a direct simulator;
* the BB(5) champion: a kernel-checked halt at 47,176,870 steps at block sizes 1..6, with and without the back
  symbol;
* undecided runs of holdouts, stopped after a few seconds: the kernel's tape equals a direct run's tape at the
  same step count;
* mutations: Quick_Sim is made to lie (a rule's step count, a rule's diff, a macro transition's step count, a
  chain move's length); the kernel must refuse, and must never report a kernel-checked result that is wrong.

The Quick_Sim tests need tools/tqs/fetch_quicksim.sh to have been run (they are skipped otherwise).

usage: python3 tools/tests/test_tqs.py   (about three minutes)
"""
import os
import random
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
TQS = os.path.join(os.path.dirname(HERE), "tqs")
sys.path.insert(0, TQS)

import kernel as K  # noqa: E402
import tqs  # noqa: E402

BB5 = "1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA"
HOLDOUTS = [
  "1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA",
  "1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA",
  "1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB",
  "1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---",
]

DSIM_C = r"""
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  const char*m=argv[1]; long long N=atoll(argv[2]);
  int ns=(strlen(m)+1)/7; int W[32][2],MV[32][2],NX[32][2];
  for(int q=0;q<ns;q++)for(int s=0;s<2;s++){const char*c=m+q*7+s*3;
    if(c[2]=='-'||c[2]=='Z'){NX[q][s]=-1;continue;} W[q][s]=c[0]-'0';MV[q][s]=c[1]=='R'?1:-1;NX[q][s]=c[2]-'A';}
  long long SZ=1<<26; unsigned char*t=calloc(SZ,1); long long h=SZ/2,lo=h,hi=h; int q=0;
  for(long long i=0;i<N;i++){int s=t[h]; if(NX[q][s]<0){printf("halt %lld\n",i+1);return 0;}
    t[h]=W[q][s]; h+=MV[q][s]; q=NX[q][s]; if(h<lo)lo=h; if(h>hi)hi=h; if(h<=0||h>=SZ-1){printf("overflow\n");return 1;}}
  long long a=lo,b=hi; while(a<=b&&!t[a])a++; while(b>=a&&!t[b])b--;
  printf("%c ",'A'+q); if(a>b){printf("0 \n");return 0;}
  printf("%lld ",h-a); for(long long i=a;i<=b;i++)putchar('0'+t[i]); putchar('\n'); return 0;}
"""

_DSIM = None


def dsim(machine, steps):
  global _DSIM
  if _DSIM is None:
    d = tempfile.mkdtemp()
    with open(os.path.join(d, "dsim.c"), "w") as f:
      f.write(DSIM_C)
    subprocess.run(["gcc", "-O2", "-o", os.path.join(d, "dsim"), os.path.join(d, "dsim.c")], check=True)
    _DSIM = os.path.join(d, "dsim")
  out = subprocess.run([_DSIM, machine, str(steps)], capture_output=True, text=True).stdout.split()
  if out[0] == "halt":
    return ("halt", int(out[1]))
  return (out[0], int(out[1]), out[2] if len(out) > 2 else "")


def have_qs():
  return os.path.exists(os.path.join(tqs.qs_code_dir(), "Quick_Sim.py"))


class TestKernelArithmetic(unittest.TestCase):
  def test_power_sums(self):
    for p in range(7):
      for n in range(12):
        want = sum(j**p for j in range(n))
        got = sum(c * n**d for d, c in enumerate(K._power_sum_coeffs(p)))
        self.assertEqual(got, want)

  def test_series_sum(self):
    x = K.var(5)
    j = K.var(K._J)
    expr = K.add(K.add(K.mul(3, K.mul(x, j)), K.mul(j, j)), 7)  # 3xj + j^2 + 7
    n = K.add(x, 2)
    s = K.series_sum(expr, n)
    for xv in range(6):
      want = sum(3 * xv * jj + jj * jj + 7 for jj in range(xv + 2))
      self.assertEqual(K.subst(s, {5: xv}), want)

  def test_provably_ge(self):
    x, y = K.var(1), K.var(2)
    self.assertTrue(K.provably_ge(K.add(x, 1), 1))
    self.assertFalse(K.provably_ge(K.sub(x, y), 0))
    self.assertFalse(K.provably_ge(x, 1))
    self.assertTrue(K.provably_ge(K.add(K.mul(2, x), Fraction(3, 2)), 1))


class TestKernelMoves(unittest.TestCase):
  def test_macro_matches_direct(self):
    """Random block sizes and step counts: the kernel's macro moves from blank
    tape agree with a direct run."""
    rng = random.Random(1)
    for machine in [BB5] + HOLDOUTS:
      ck = K.Checker(machine, 1, False)
      st = ck.blank()
      total = 0
      for _ in range(40):
        n = rng.randint(1, 50)
        if st.macro(n, ck.tm) is not None:
          break
        total += n
      q, h, s = tqs.expand_state(st)
      self.assertEqual((q, h, s), dsim(machine, total), machine)

  def test_chain_rejects_wrong_claims(self):
    ck = K.Checker(BB5, 1, False)
    st = K.State([((0,), K.INF), ((1,), 5)], [((0,), K.INF), ((1,), 3)], 1, K.RIGHT, 1)
    # In state B, reading 1 BB5 writes 1 and moves right in B: a chain over 1^3.
    steps = st.chain(ck.tm, 0)
    self.assertEqual(steps, 3)
    st2 = K.State([((0,), K.INF), ((1,), 5)], [((0,), K.INF), ((1,), 3)], 0, K.RIGHT, 1)
    with self.assertRaises(K.KernelError):
      st2.chain(ck.tm, 0)  # A on 1 moves left: no chain


@unittest.skipUnless(have_qs(), "Quick_Sim not fetched (run tools/tqs/fetch_quicksim.sh)")
class TestQuickSim(unittest.TestCase):
  def test_bb5_all_block_sizes(self):
    for n in range(1, 7):
      for back in (True, False):
        rep = tqs.run(BB5, seconds=60, block_size=n, back=back)
        self.assertEqual(rep["trust"], "kernel-checked", (n, back, rep.get("kernel_failure")))
        self.assertEqual(rep["verdict"], "HALT")
        self.assertEqual(rep["steps_exact"], "47176870")
        self.assertEqual(rep["nonzeros"], "4097")  # + the halting transition's 1 = 4098

  def test_undecided_runs_match_direct(self):
    for machine in HOLDOUTS:
      for n in (0, 2):
        rep = tqs.run(machine, seconds=4, block_size=n or None, stop_when=lambda st, s: s > 3 * 10**6)
        self.assertEqual(rep["trust"], "kernel-checked", (machine, n, rep.get("kernel_failure")))
        st = rep["_kernel_state"]
        steps = int(rep["steps_exact"])
        if steps > 5 * 10**7:
          continue
        self.assertEqual(tqs.expand_state(st), dsim(machine, steps), (machine, n))


@unittest.skipUnless(have_qs(), "Quick_Sim not fetched (run tools/tqs/fetch_quicksim.sh)")
class TestStartConfig(unittest.TestCase):
  def test_start_from_snapshot(self):
    """Start from a direct run's tape after N steps; the checked run of S more
    steps must equal a direct run of N + S steps."""
    for machine in HOLDOUTS[:3]:
      for k in (1, 2, 3):
        N = 200_000
        q, h, tape = dsim(machine, N)
        left, right = tape[:h], tape[h:]
        left = "0" * (-len(left) % k) + left
        right = right + "0" * (-len(right) % k)
        start = {"left": [[left, 1]] if left else [], "right": [[right, 1]] if right else [], "state": q, "dir": "R"}
        rep = tqs.run(machine, seconds=3, block_size=k, start=start, stop_when=lambda st, s: s > 10**6)
        self.assertEqual(rep["trust"], "kernel-checked", (machine, k, rep.get("kernel_failure")))
        S = int(rep["steps_exact"])
        if N + S > 5 * 10**7:
          continue
        self.assertEqual(tqs.expand_state(rep["_kernel_state"]), dsim(machine, N + S), (machine, k))

  def test_resume_chain(self):
    """Two chunks (the second resumed from the first's final configuration)
    end where one direct run ends."""
    machine = HOLDOUTS[1]
    r1 = tqs.run(machine, seconds=3, block_size=2, stop_when=lambda st, s: s > 10**5)
    self.assertEqual(r1["trust"], "kernel-checked")
    r2 = tqs.run(machine, seconds=3, block_size=2, start=r1["final_config"], stop_when=lambda st, s: s > 10**5)
    self.assertEqual(r2["trust"], "kernel-checked")
    self.assertEqual(r2["start_config_sha256"], r1["final_config_sha256"])
    total = int(r1["steps_exact"]) + int(r2["steps_exact"])
    self.assertEqual(tqs.expand_state(r2["_kernel_state"]), dsim(machine, total))


@unittest.skipUnless(have_qs(), "Quick_Sim not fetched (run tools/tqs/fetch_quicksim.sh)")
class TestMutations(unittest.TestCase):
  """Make Quick_Sim lie; the kernel must notice."""

  @classmethod
  def setUpClass(cls):
    tqs.import_qs()

  def _run_mutated(self, patch, unpatch, machine=BB5, n=6):
    patch()
    try:
      return tqs.run(machine, seconds=30, block_size=n)
    finally:
      unpatch()

  def _assert_caught(self, rep):
    self.assertNotEqual(rep["trust"], "kernel-checked", rep)
    self.assertFalse(rep.get("kernel_ok", False))

  def test_rule_steps_off_by_one(self):
    PS = tqs.Proof_System.Proof_System
    orig = PS.add_rule

    def add_rule(self, rule, stripped_config):
      rule.num_steps = rule.num_steps + 1
      return orig(self, rule, stripped_config)

    rep = self._run_mutated(lambda: setattr(PS, "add_rule", add_rule), lambda: setattr(PS, "add_rule", orig))
    self._assert_caught(rep)
    self.assertTrue(any("step count" in r["error"] for r in rep["rules_failed"]), rep["rules_failed"])

  def test_rule_diff_wrong(self):
    PS = tqs.Proof_System.Proof_System
    orig = PS.add_rule

    def add_rule(self, rule, stripped_config):
      for half in rule.diff_tape.tape:
        for b in half:
          if not getattr(b.num, "is_inf", False) and b.num != 0:
            b.num = b.num + 1
            return orig(self, rule, stripped_config)
      return orig(self, rule, stripped_config)

    rep = self._run_mutated(lambda: setattr(PS, "add_rule", add_rule), lambda: setattr(PS, "add_rule", orig))
    self._assert_caught(rep)

  def test_rule_min_lowered(self):
    """Lowering a rule's minimum may or may not leave a valid rule; either the
    kernel refuses it, or the run it checks is right."""
    PS = tqs.Proof_System.Proof_System
    orig = PS.add_rule

    def add_rule(self, rule, stripped_config):
      for half in rule.initial_tape.tape:
        for b in half:
          n = b.num
          if isinstance(n, tqs.Algebraic_Expression.Expression) and not n.is_const and n.const >= 1:
            b.num = n - 1
      return orig(self, rule, stripped_config)

    for machine, n in ((BB5, 6), (BB5, 3), (HOLDOUTS[0], 2)):
      rep = self._run_mutated(lambda: setattr(PS, "add_rule", add_rule), lambda: setattr(PS, "add_rule", orig), machine, n)
      if rep["trust"] == "kernel-checked" and rep["verdict"] == "HALT":
        self.assertEqual(rep["steps_exact"], "47176870")

  def test_macro_steps_wrong(self):
    TMm = tqs.Turing_Machine
    orig = TMm.Block_Macro_Machine.eval_trans

    def eval_trans(self, *a, **kw):
      t = orig(self, *a, **kw)
      if a[0] == TMm.Block_Symbol((1,) * self.block_size):
        return t.replace(num_base_steps=t.num_base_steps + 1)
      return t

    rep = self._run_mutated(
      lambda: setattr(TMm.Block_Macro_Machine, "eval_trans", eval_trans),
      lambda: setattr(TMm.Block_Macro_Machine, "eval_trans", orig),
      BB5,
      3,
    )
    self._assert_caught(rep)

  def test_chain_length_wrong(self):
    Tape = tqs.Tape.Chain_Tape
    orig = Tape.apply_chain_move
    calls = [0]

    def apply_chain_move(self, new_symbol):
      n = orig(self, new_symbol)
      calls[0] += 1
      if calls[0] == 50 and not getattr(n, "is_inf", False):
        top = self.tape[not self.dir][-1]
        top.num = top.num + 1  # one more copy written than crossed
      return n

    rep = self._run_mutated(lambda: setattr(Tape, "apply_chain_move", apply_chain_move),
                            lambda: setattr(Tape, "apply_chain_move", orig), BB5, 2)
    self._assert_caught(rep)


if __name__ == "__main__":
  unittest.main()
