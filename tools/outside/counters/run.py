"""DeepMind reductions whose step rules are only inside the proofs, written out by hand as programs.

usage: python3 tools/outside/counters/run.py check [MACHINE...]           compare with the machine itself
       python3 tools/outside/counters/run.py run SECONDS [-j N] [MACHINE...]   run from blank tape, keep the deepest
                                                                          run of each machine in runs.json
check does two things: the map's tapes from its start are looked for, in order, in the machine's run from blank tape
(find_tapes.c), and random states, not only reachable ones, are run directly until they are on the next state's tape
(reach.c). The second one goes through every rule, halts included.
"""
import copy
import json
import os
import random
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import multiplier  # noqa: E402
import needle3  # noqa: E402
import needle5  # noqa: E402
import odometer  # noqa: E402

sys.set_int_max_str_digits(0)
RUNS = os.path.join(HERE, "runs.json")

# machine: (map, start, state index of the head, is the left counter on the right side of the tape)
NEEDLES = {
    "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---": (needle5, (1, 0b01110000, 8, 1), 1, False),
    "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---": (needle5, (2, 0, 2, 1), 1, False),
    "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---": (needle5, (2, 0b00110011111, 11, 2), 0, True),
    "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---": (needle3, (0, 0, 2, 1), 1, False),
    "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---": (needle3, (0, 0, 2, 1), 1, False),
}
MACHINES = list(NEEDLES) + list(odometer.MACHINES) + multiplier.MACHINES


def file_of(m):
    if m in multiplier.MACHINES:
        return "multiplier.py"
    return NEEDLES[m][0].__name__ + ".py" if m in NEEDLES else "odometer.py"


def program(name, src, folder):
    exe = os.path.join(folder, name)
    subprocess.run(["gcc", "-O2", "-o", exe, src], check=True)
    return exe


class Needle:
    """the two binary counter maps behind the interface of Odometer: changes the state, returns bits of a bound"""

    def __init__(self, m):
        self.mod, (a, V, L, Z), self.state, self.mirror = NEEDLES[m]
        self.start = [(a, self.mod.mpz(V), L, self.mod.mpz(Z))]

    def step(self, s):
        n, bits = self.mod.step(s[0])
        s[0] = n
        return (1 << (bits - 1)) if n else 0

    def tape(self, s):
        return self.mod.tape(s[0], self.state, self.mirror)

    def small(self, s):
        return s[0][2] < 20000

    def random(self, rnd):
        five = self.mod is needle5
        lz, L = rnd.randint(1, 7), 0
        Z = rnd.choice([rnd.randint(1, 2 ** lz - 1), 1 << rnd.randint(0, lz - 1)])
        L = rnd.randint(lz + 1, 10)
        V = rnd.randint(0, 2 ** L - 1 - 2 ** lz)
        mode = rnd.choice([1, 2] if five else [0, 1, 2])
        if not five and rnd.random() < .1:
            mode, V = 0, Z                          # the only halt
        if five and mode == 1:
            V, Z = V & ~1, Z | 1
        if five and mode == 2 and Z & (Z - 1) == 0 and self.mod.tz(Z) > 3:
            Z += 1                                  # too many steps for a direct run
        return [(mode, self.mod.mpz(V), L, self.mod.mpz(Z))]


class Odo:
    def __init__(self, m):
        self.m, self.start = odometer.start(m)
        self.tape, self.small = self.m.tape, lambda s: True

    def step(self, s):
        """on to the next state whose mode has a tape"""
        n = self.m.step(s)
        while n and s[0] not in self.m.sides:
            k = self.m.step(s)
            n = k and n + k
        return n

    def random(self, rnd):
        mode = rnd.choice([q for q in self.m.sides if q != "right"])
        st = [rnd.randrange(len(self.m.words) if rnd.random() < .3 else 3) for _ in range(rnd.randint(mode == "A", 9))]
        while st and st[-1] == self.m.never_top:
            st.pop()
        return [mode, st, [rnd.randrange(2) for _ in range(rnd.randint(0, 8))]]


def machine(m):
    if m in multiplier.MACHINES:
        return multiplier.Multiplier(m)
    return Needle(m) if m in NEEDLES else Odo(m)


def check(ms):
    with tempfile.TemporaryDirectory() as d:
        find = program("find", os.path.join(HERE, "..", "find_tapes.c"), d)
        reach = program("reach", os.path.join(HERE, "..", "reach.c"), d)

        def one(m):
            M, rnd = machine(m), random.Random(1)
            s, T = M.start, []
            while len(T) < 400 and s and s[0] and M.small(s):
                T.append(M.tape(s))
                if not M.step(s):
                    break
            f = subprocess.run([find, m, "2e8"], input="\n".join(T) + "\n", text=True, capture_output=True).stdout.split()
            lines, bound, halts = [], [], 0
            while len(lines) < (400 if m in NEEDLES else 3000):
                s = M.random(rnd)
                a, t = M.tape(s), copy.deepcopy(s)
                try:
                    n = M.step(t)
                except ValueError:                  # a word that the map leaves out
                    continue
                halts += n == 0
                lines.append(a + ";" + (M.tape(t) if n else "halt"))
                bound.append(n)
            r = [int(x) for x in subprocess.run([reach, m, "3e8"], input="\n".join(lines) + "\n", text=True,
                                                capture_output=True).stdout.split()]
            exact = m in multiplier.MACHINES        # its step counts are exact; a halt is counted as 0
            bad = sum(x < n or exact and n > 0 and x != n for x, n in zip(r, bound)) + len(lines) - len(r)
            return m, f, len(T), len(lines), halts, bad

        failed = 0
        with ThreadPoolExecutor(3) as ex:
            for m, f, n, k, halts, bad in ex.map(one, ms):
                print(f"{m}: {f[0]} of its first {n} tapes found in {int(f[1]):,} steps; {k} random states, "
                      f"{halts} of them halting, {bad} wrong", flush=True)
                failed += bad > 0 or int(f[0]) < 3
    print(len(ms), "maps checked,", failed, "failed")
    return failed > 0


def rules_text(m):
    M, st, w = odometer.MACHINES[m]
    out = []

    def line(a, b, v):
        out.append(f"{a} {b} H . -" if v is None else "%s %s %s %s %s" % (
            a, b, v[0], "".join(map(str, v[1])) or ".", "".join(map(str, v[2][::-1])) or "-"))
    for q, r in M.rules.items():
        for k, v in r.items():
            line(q, "".join(map(str, k[::-1])), v)
    for t, v in M.special.items():
        line("X", t, v)
    return "\n".join(out + [f"S {''.join(map(str, st))} {w or '-'}"]) + "\n", M.K


def long_run(m, seconds, exe):
    if m in multiplier.MACHINES:
        M, s, steps, n, last, t0 = machine(m), None, 47, 0, 47, time.time()
        s = M.start
        while time.time() - t0 < seconds:
            near, k = M.near, M.step(s)
            n, steps = n + 1, steps + k
            if M.near > near:
                last = steps
            if not k:
                return {"macro": n, "log10": len(str(steps)) - 1, "end": "HALT"}
        return {"macro": n, "log10": len(str(steps)) - 1, "end": "ran", "near": M.near, "near_last_log10": len(str(last)) - 1}
    if m not in NEEDLES:
        text, K = rules_text(m)
        o = subprocess.run([exe, str(seconds), str(K)], input=text, text=True, capture_output=True).stdout.split()
        return {"macro": int(o[1]), "log10": int(o[2]) - 1, "end": "ran" if o[0] == "RAN" else " ".join(o)}
    M = machine(m)
    s, step, n, best, t0 = M.start[0], M.mod.step, 0, 1, time.time()
    while time.time() - t0 < seconds:
        for _ in range(200):
            t, bits = step(s)
            n, best = n + 1, max(best, bits)
            if t is None:
                return {"macro": n, "log10": int((best - 1) * 0.30102999), "end": "HALT"}
            s = t
    return {"macro": n, "log10": int((best - 1) * 0.30102999), "end": "ran"}


def child(args):
    return dict(long_run(*args), seconds=args[1])


def run(seconds, jobs, ms):
    from multiprocessing import Pool
    data = {}
    if os.path.exists(RUNS):
        with open(RUNS) as f:
            data = json.load(f)
    with tempfile.TemporaryDirectory() as d, Pool(jobs) as pool:
        exe = program("odometer", os.path.join(HERE, "odometer.c"), d)
        for m, r in zip(ms, pool.imap(child, [(m, seconds, exe) for m in ms])):
            print(m, json.dumps(r), flush=True)
            if r["log10"] >= data.get(m, {}).get("log10", 0) or r["end"] != "ran":
                data[m] = dict(r, map=file_of(m))
                with open(RUNS, "w") as f:
                    json.dump(data, f, indent=1, sort_keys=True)
                    f.write("\n")


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[:1] == ["check"]:
        sys.exit(check(a[1:] or MACHINES))
    elif a[:1] == ["run"]:
        sec, a, j = int(a[1]), a[2:], 2
        if a[:1] == ["-j"]:
            j, a = int(a[1]), a[2:]
        run(sec, j, a or MACHINES)
    else:
        print(__doc__)
