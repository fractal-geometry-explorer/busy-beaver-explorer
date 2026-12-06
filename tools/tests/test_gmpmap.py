"""gmpmap (tools/sweep/gmp): every map module compiles, and the C engine agrees with the Python modules on a few
maps of different kinds (orbits with and without accel, random states, checkpoint hand-over both ways).
The full check is `python3 tools/sweep/gmp/difftest.py` (all maps, about 6 minutes)."""
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GMP = os.path.join(ROOT, "tools", "sweep", "gmp")
MAPS = [
    "m_1RB1RB_1LC0RE_ZZZ1LD_0RA1LB_1RA1LF_0LE1LE",   # two big numbers, tags
    "m_1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_ZZZ0RD",   # frame map, cycle_accel builtin
    "m_1RB0LF_1LC1RA_0RE0RD_ZZZ1LE_1LF1RC_1LC1LA",   # constant dict, nested def, for-range, label concatenation
    "m_1RB1RE_1LC1LD_ZZZ1LA_1LB1LE_0RF0RA_1LD1RF",   # "%d" labels, tuple membership and comparison
    "m_1RB1LF_0RC1RD_1LA1LD_1LE0RA_ZZZ1LC_0LA1LA",   # Lean mapc (was redmaps.c)
]


def main():
    if not shutil.which("cc"):
        print("SKIP: no C compiler")
        return 0
    d = tempfile.mkdtemp(prefix="test_gmpmap_")
    try:
        exe = os.path.join(d, "gmpmap")
        r = subprocess.run(["cc", "-O2", "-o", exe, os.path.join(GMP, "gmpmap.c"), "-l:libgmp.so.10"],
                           capture_output=True, text=True)
        if r.returncode:
            print("SKIP: cannot build against libgmp.so.10:", r.stderr.strip()[:300])
            return 0
        r = subprocess.run([sys.executable, os.path.join(GMP, "gmc.py"), "--all", os.path.join(d, "all")],
                           capture_output=True, text=True)
        print(r.stdout.strip().splitlines()[-1])
        if r.returncode or "failed 0" not in r.stdout:
            print(r.stdout)
            return 1
        r = subprocess.run([sys.executable, os.path.join(GMP, "difftest.py")] + MAPS +
                           ["--gmpmap", exe, "--seconds", "3", "--orbit", "3000", "--random", "400",
                            "--ckpt-steps", "800", "--keep", os.path.join(d, "gmb")], capture_output=True, text=True)
        print(r.stdout)
        if r.returncode:
            print(r.stderr[-2000:])
            return 1
        return 0
    finally:
        shutil.rmtree(d, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
