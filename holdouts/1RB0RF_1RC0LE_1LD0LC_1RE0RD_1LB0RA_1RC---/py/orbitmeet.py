"""Do the runs of this machine and of its mirror twin ever meet?  (item 49 of leads-50-20261207, 7 December 2026)

usage: python3 orbitmeet.py STEPS        (1e9: 10 s; 2e11: about 25 minutes)

Compiles ../c/orbitmeet.c, runs this table from blank tape in state A (this machine) and in state E (the run of
1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---, mirrored), and reports
1. whether any event configuration of one run (head in C, nothing but 0 at or left of it) equals one of the other,
   at any two times (a shared configuration would make every later event shared);
2. for each run, from which event on the last 3000 cells of the word are the same at every later event, and
   whether the two runs' frozen right ends agree.
"""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    steps = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 9
    src, exe = os.path.join(HERE, "..", "c", "orbitmeet.c"), "/tmp/orbitmeet"
    subprocess.run(["gcc", "-O2", "-o", exe, src], check=True)
    ev = {}
    for name, st in (("A", "0"), ("E", "4")):
        out = subprocess.run([exe, st, str(steps)], check=True, capture_output=True, text=True).stdout
        ev[name] = [l.split() for l in out.splitlines()]
    common = {x[2] for x in ev["A"]} & {x[2] for x in ev["E"]}
    print(f"{steps:.3g} steps: {len(ev['A'])} and {len(ev['E'])} events; configurations in common: {len(common)}")
    tails = {}
    for name, L in ev.items():
        k = len(L) - 1
        while k > 0 and L[k - 1][3] == L[-1][3]:
            k -= 1
        tails[name] = L[-1][3]
        print(f"start {name}: the last 3000 cells are the same from event {k} (step {L[k][0]}) to the end "
              f"({len(L) - k} events)")
    print("the two frozen right ends", "agree" if tails["A"] == tails["E"] else "differ")


if __name__ == "__main__":
    main()
