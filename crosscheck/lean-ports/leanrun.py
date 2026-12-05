"""Evaluate Lean expressions against a machine folder's compiled modules and return the printed lines.

The machine's Lean files must be compiled first (its lean/check.sh, which writes lean/out/ and tools/lean/out/).
`lean_lines(lean_dir, imports, body)` writes a scratch file that imports the modules, appends `body` (Lean code
whose `#eval`s print one result per line with IO.println), runs `lean` with LEAN_PATH set to the library, the
shared tools/lean/out and lean_dir/out, and returns stdout split into lines.
"""
import os, subprocess, tempfile, shutil

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LEAN = os.environ.get("LEAN") or shutil.which("lean") or "/opt/lean-4.34.0/bin/lean"
LEANLIB = os.environ.get("LEANLIB") or os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(LEAN))), "lib", "lean")


def build(lean_dir):
    """run the folder's check.sh unless its out/ already exists"""
    if not os.path.isdir(os.path.join(lean_dir, "out")):
        subprocess.run(["bash", os.path.join(lean_dir, "check.sh")], check=True, stdout=subprocess.DEVNULL)


PRELUDE = """
/-- the test inputs: one line per input, numbers separated by spaces (a line may be empty) -/
def readInputs (p : String) : IO (Array (List Nat)) := do
  let s ← IO.FS.readFile p
  return (s.splitOn "\n").toArray.filterMap fun line =>
    if line.startsWith "#" || line == "" then none
    else some ((line.splitOn " ").filter (· ≠ "") |>.map String.toNat!)
"""


def lean_lines(lean_dir, imports, body, extra_dirs=(), timeout=3600, inputs=None):
    """`inputs`: a list of lists of naturals, written one per line to a file whose path the body reads as INPUTS
    (`let xs ← readInputs INPUTS`); an empty list is written as the line `-` and comes back as []"""
    build(lean_dir)
    path = [LEANLIB, os.path.join(ROOT, "tools", "lean", "out"), os.path.join(lean_dir, "out")]
    path += [os.path.join(d, "out") for d in extra_dirs]
    with tempfile.TemporaryDirectory() as td:
        inp = os.path.join(td, "inputs.txt")
        if inputs is not None:
            open(inp, "w").write("".join((" ".join(map(str, x)) if x else "-") + "\n" for x in inputs))
        src = "".join(f"import {m}\n" for m in imports) + PRELUDE.replace('else some', 'else if line == "-" then some [] else some') \
            + f'def INPUTS : String := "{inp}"\n' + body + "\n"
        f = os.path.join(td, "DiffTest.lean")
        open(f, "w").write(src)
        r = subprocess.run([LEAN, f], capture_output=True, text=True, timeout=timeout,
                           env=dict(os.environ, LEAN_PATH=":".join(path)), cwd=lean_dir)
    if r.returncode != 0:
        raise RuntimeError("lean failed:\n" + r.stdout[-3000:] + r.stderr[-3000:])
    return [x for x in r.stdout.splitlines() if x.strip()]


def lean_list(xs):
    """a Python value as a Lean literal (ints, lists, tuples)"""
    if isinstance(xs, bool):
        return "true" if xs else "false"
    if isinstance(xs, int):
        return str(xs)
    if isinstance(xs, tuple):
        return "(" + ", ".join(lean_list(x) for x in xs) + ")"
    return "[" + ", ".join(lean_list(x) for x in xs) + "]"
