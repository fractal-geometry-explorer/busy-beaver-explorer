"""Check c/digits_acc.c on random lists: the run-length tape against the cell-by-cell machine.

For each random list (a prefix, up to five blocks of 6 to 1,209 copies with random digits, and a last block) the
accelerator is run three ways for VISITS visits:
  CHECK 2  both tapes at every visit the digit rule does not cover, stopping at the first difference;
  CHECK 0  the run-length tape alone (the tape stays in run-length form while the list cannot be read back);
  CHECK 3  the cell-by-cell machine alone;
and the last two must end with the same list, or halt at the same visit.

usage: python3 holdouts/MACHINE/py/acc_check.py BINARY [SEED [LISTS [VISITS]]]      (defaults 12 80 3000)
"""
import random
import subprocess
import sys


def main():
    binary = sys.argv[1]
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    lists = int(sys.argv[3]) if len(sys.argv) > 3 else 80
    visits = sys.argv[4] if len(sys.argv) > 4 else "3000"
    random.seed(seed)
    sizes = [6, 12, 18, 24, 36, 210, 216, 330, 600, 1206]
    bad = halts = 0
    for _ in range(lists):
        args = [random.choice(["1", "10", "-"])]
        for _ in range(random.randint(1, 5)):
            args.append(str(random.choice(sizes[:random.randint(4, 10)]) + random.choice([0, 0, 0, 1, 2, 3])))
            args.append(random.choice("ABCD") + random.choice(["", "", "1", "2"]))
        args.append(str(random.randint(3, 300)))

        def run(check):
            out = subprocess.run([binary, visits, "0", check] + args, capture_output=True, text=True).stdout
            return [line for line in out.split("\n") if line.startswith(("END", "HALT", "RLE MISMATCH"))]

        both, rle, cells = run("2"), run("0"), run("3")
        if rle != cells or any(line.startswith("RLE") for line in both):
            bad += 1
            print("DIFFERENCE", " ".join(args), both, rle, cells)
        halts += any(line.startswith("HALT") for line in cells)
    print(f"seed {seed}: {lists} lists, {bad} differences, {halts} of the lists halt")


if __name__ == "__main__":
    main()
