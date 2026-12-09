"""Check c/raysim.cpp (the ray-among-walls accelerated simulator) against direct simulation (c/leftsnaps.c).

usage: python3 py/check_raysim.py [STEPS]        (default 10^9; about 30 s)

Builds both in a temporary directory, runs both for STEPS steps and compares every snapshot of the tape taken when
the head reaches a new left cell in state D (once per sweep): they must be byte-identical.  Trust level: trusted
computation (our C, checked against our C).
"""
import hashlib
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
C = os.path.join(HERE, "..", "c")


def main():
    steps = sys.argv[1] if len(sys.argv) > 1 else "1000000000"
    with tempfile.TemporaryDirectory() as d:
        subprocess.run(["gcc", "-O3", "-o", f"{d}/ls", f"{C}/leftsnaps.c"], check=True)
        subprocess.run(["g++", "-O2", "-o", f"{d}/rs", f"{C}/raysim.cpp"], check=True)
        hashes = []
        for cmd in ([f"{d}/ls", steps], [f"{d}/rs", steps, "1"]):
            p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
            h, n = hashlib.sha256(), 0
            for line in p.stdout:
                parts = line.split()
                if len(parts) == 4 and parts[1] == "D":
                    h.update(line.encode())
                    n += 1
            p.wait()
            hashes.append((n, h.hexdigest()))
    print(f"direct: {hashes[0][0]} sweep snapshots, raysim: {hashes[1][0]}")
    if hashes[0] == hashes[1]:
        print(f"SAME ({hashes[0][1][:16]})")
    else:
        print("DIFFERENT")
        sys.exit(1)


if __name__ == "__main__":
    main()
