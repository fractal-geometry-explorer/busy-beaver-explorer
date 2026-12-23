"""autoseq (tools/py/autoseq): the self test with the fixed seed and two more seeds, and the command line.

    python3 tools/tests/test_autoseq.py
"""
import os
import subprocess
import sys

PY = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "py")


def run(*args):
    r = subprocess.run([sys.executable, "-m"] + list(args), cwd=PY, capture_output=True, text=True)
    assert r.returncode == 0, r.stdout + r.stderr
    return r.stdout


for seed in ([], ["1"], ["2"]):
    out = run("autoseq.selftest", *seed)
    assert "autoseq self test ok" in out, out
assert run("autoseq", "decide", "E n. A i < 3. T[n+i] = 1", "--seq", "T=thue_morse").strip() == "FALSE"
assert run("autoseq", "decide", "E n. A i < 2. T[n+i] = 1", "--seq", "T=tm").strip() == "TRUE"
assert "longest run of [0] in S: 4" in run("autoseq", "maxrun", "S=rs", "--letter", "0")
bits = os.path.join(PY, "autoseq", "examples", "copybits_1RB0RC_0LA0RA_1e9.txt")
assert "    8       256  256" in run("autoseq", "kernel", bits, "--support", "12")
print("test_autoseq ok")
