"""Self test of the batch exporter on five toy maps with known answers (about 10 s).

usage (from tools/py):  python3 -m budgetlp.batch.selftest
"""
import os
import tempfile

from . import run as R

TOY = '''
/-- b only grows: the potential b >= 1 excludes the halt. -/
def up (a b : Nat) : Option (Nat × Nat) :=
  if b = 0 then none
  else if a % 2 = 0 then some (a / 2, b + 1)
  else some (3 * a + 1, b + 2)

/-- a stays even, and only an odd a can halt: no potential without residues, one at modulus 2. -/
def par (a b : Nat) : Option (Nat × Nat) :=
  if a % 2 = 0 then some (a + 2, b)
  else if b = 0 then none
  else some (a, b - 1)

/-- Two halting cases that no single inequality excludes; a >= 1 and b >= 1 together do. -/
def two (a b : Nat) : Option (Nat × Nat) :=
  if a = 0 then none else if b = 0 then none else some (a + 1, b + 1)

/-- The flag b is 0 or 2 on the orbit, and the halt sits at b = 1 between them: no single linear potential
at modulus 1, but one piece per rule works. -/
def zig (a b : Nat) : Option (Nat × Nat) :=
  if b = 0 then some (a + 1, 2)
  else if b = 2 then some (a, 0)
  else if a < 4 then some (0, 1)
  else none

inductive St where
  | L (n : Nat)
  | R (n k : Nat)

/-- A counter that really runs out: no potential at any modulus. -/
def down : St → Option St
  | .L 0 => none
  | .L (n + 1) => some (.R n 0)
  | .R n k => if k < 3 then some (.R n (k + 1)) else some (.L n)
'''


def main():
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(os.path.join(d, "toy", "lean"))
        open(os.path.join(d, "toy", "lean", "Toy.lean"), "w").write(TOY)
        R.HOLDOUTS = d
        want = [("up", "(5, 1)", [1, 2], "budget", 1), ("par", "(4, 0)", [1, 2], "budget", 2),
                ("two", "(1, 1)", [1], "budget", 1), ("down", ".L 1000000", [1, 2, 3], "none", None)]
        for entry, start, mods, status, n in want:
            r = R.work((dict(m="toy", entry=entry, start=start), mods, 60, False, 30))
            assert r["status"] == status, (entry, r)
            assert r["rules_vs_map"][0], r
            if status == "budget":
                t = r["tries"][-1]
                assert t["N"] == n and t["verified_exact"] and t["orbit_violation"] is None, t
                assert (t["result"] == "conjunction") == (entry == "two"), t
            print("%-5s %s%s" % (entry, r["status"], "" if n is None else " at modulus %d" % n))
        from .piecewise import search
        spec = dict(m="toy", entry="zig", start="(5, 0)")
        r = R.work((spec, [1], 60, False, 30))
        assert r["status"] == "none", r
        e = search(spec, 1, [1], 30, steps=60, log=lambda *x: None)["tries"][0]
        assert e["result"] in ("budget", "conjunction") and e["verified_exact"] and e["orbit_violation"] is None, e
        print("zig   none with one potential, %s with one piece per rule" % e["result"])
    print("budgetlp batch self test ok")


if __name__ == "__main__":
    main()
