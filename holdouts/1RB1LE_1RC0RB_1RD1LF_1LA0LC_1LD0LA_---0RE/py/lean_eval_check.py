"""Run the Lean definition `mac` (lean/RebuildComplete.lean) with #eval on macro states and compare it with the closed
form (py/closed.py): the first K macro states of the exact run from blank tape and T random ones.

usage: python3 lean_eval_check.py K T SEED     (needs the oleans in lean/out, see lean/check.sh)
"""
import os, sys, random, subprocess, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import closed


def lst(N, w=None):
    """N as a list of w digits, lowest first (w = its bit length by default)"""
    return "[" + ", ".join("true" if (N >> i) & 1 else "false" for i in range(N.bit_length() if w is None else w)) + "]"


def main():
    K, T, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    st = closed.exact_states(K)
    rnd = random.Random(seed)
    cases = [s for s in st]
    wide = 0
    for a, b, n, N in cases:      # on the tape the counter is written with n + 1 digits, the bound of rebuild_complete
        if N.bit_length() > n + 1: wide += 1
    for _ in range(T):
        B = rnd.randint(8, 60)
        N = (1 << B) | rnd.getrandbits(B)
        cases.append((rnd.randint(0, 1), rnd.randint(0, 1), B + rnd.randint(0, 2), N))
    lines = ["import RebuildComplete", "open H14216", "", "def bb (b : Bool) : Nat := if b then 1 else 0",
             "def flags (H : List Bool) : Nat := if H = hdr0 then 0 else if H = hdr1 then 1 else if H = hdr2 then 2 else 3", ""]
    exp = []
    for i, (a, b, n, N) in enumerate(cases):
        e = closed.step(a, b, n, N)
        exp.append(e)
        lines.append(f"#eval (match mac {'true' if a else 'false'} {'true' if b else 'false'} {n} {lst(N, n + 1 if i < K else None)} with "
                     f"| some (H, n', X, M) => s!\"{i} {{flags H}} {{n'}} {{X - M}}\" | none => \"{i} none\")")
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "EvalCheck.lean")
        open(f, "w").write("\n".join(lines) + "\n")
        lib = os.path.join(os.path.dirname(subprocess.check_output(["bash", "-lc", "command -v lean"]).decode().strip()), "..", "lib", "lean")
        env = dict(os.environ, LEAN_PATH=":".join([lib, os.path.join(HERE, "..", "..", "..", "tools", "lean", "out"), os.path.join(HERE, "..", "lean", "out")]))
        out = subprocess.run(["lean", f], capture_output=True, text=True, env=env).stdout
    got = {}
    for line in out.splitlines():
        line = line.strip().strip('"')
        p = line.split()
        if p and p[0].isdigit(): got[int(p[0])] = p[1:]
    agree = undefined_both = lean_none = bad = 0
    for i, e in enumerate(exp):
        g = got.get(i)
        if g is None: bad += 1; print("no output for", i); continue
        if g == ["none"]:
            if e is None: undefined_both += 1
            else: lean_none += 1; print("mac undefined at", i, cases[i][:3], "digits", cases[i][3].bit_length())
            continue
        fl, n2, v = int(g[0]), int(g[1]), int(g[2])
        if e is not None and (fl, n2, v) == (2 * e[0] + e[1], e[2], e[3]): agree += 1
        else: bad += 1; print("differs", i, cases[i][:3], g, e)
    print(f"run states with more than n + 1 digits: {wide}")
    print(f"{len(cases)} macro states ({K} from the run from blank tape, written with n + 1 digits; {T} random): Lean's mac agrees with the closed "
          f"form on {agree}; {lean_none} where mac is undefined (the walk reaches the top), {undefined_both} undefined in "
          f"both; {bad} differ")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
