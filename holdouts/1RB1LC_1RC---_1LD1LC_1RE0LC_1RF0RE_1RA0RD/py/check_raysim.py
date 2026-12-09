"""Check c/raysim.cpp (the ray-among-walls accelerated simulator) against direct simulation (c/leftsnaps.c).

usage: python3 py/check_raysim.py [STEPS]        (default 10^9; about a minute)

The same script sits in the folders of 1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD and
1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF and checks the machine of its folder.  Builds both programs in a temporary
directory, runs both for STEPS steps and compares every snapshot of the tape taken when the head reaches a new left
cell in the state that extends the tape on the left (C for 1RB1LC_..., E for 1RB0RD_...; raysim calls it D, M's
name): they must be byte-identical.  Trust level: trusted computation (our C, checked against our C).
"""
import hashlib
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
C = os.path.join(HERE, "..", "c")
LEFTST = {"1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD": "C", "1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF": "E"}
M = os.path.basename(os.path.dirname(HERE))


def main():
    steps = sys.argv[1] if len(sys.argv) > 1 else "1000000000"
    with tempfile.TemporaryDirectory() as d:
        subprocess.run(["gcc", "-O3", "-o", f"{d}/ls", f"{C}/leftsnaps.c"], check=True)
        subprocess.run(["g++", "-O2", "-o", f"{d}/rs", f"{C}/raysim.cpp"], check=True)
        hashes = []
        for cmd, st in (([f"{d}/ls", M, steps], LEFTST[M]), ([f"{d}/rs", M, steps, "1"], "D")):
            p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
            h, n = hashlib.sha256(), 0
            for line in p.stdout:
                parts = line.split()
                if len(parts) == 4 and parts[1] == st:
                    h.update(f"{parts[0]} {parts[2]} {parts[3]}\n".encode())
                    n += 1
            p.wait()
            hashes.append((n, h.hexdigest()))
    print(f"{M}: direct: {hashes[0][0]} sweep snapshots, raysim: {hashes[1][0]}")
    if hashes[0] == hashes[1] and hashes[0][0] > 0:
        print(f"SAME ({hashes[0][1][:16]})")
    else:
        print("DIFFERENT")
        sys.exit(1)


if __name__ == "__main__":
    main()
