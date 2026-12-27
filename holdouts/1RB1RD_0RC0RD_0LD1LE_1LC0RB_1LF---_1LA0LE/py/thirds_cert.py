"""Write lean/ThirdsCert.lean: a closed set of situations which shows that the machine enters the cells left of
everything it has visited three at a time, always in state E (`lean/Thirds.lean` has the meaning and the proof).

usage: python3 thirds_cert.py > ../lean/ThirdsCert.lean

A situation is (state, head cell, left word, right word): the 6 nearest visited cells on the left (2 = beyond the last
visited cell) and the 5 nearest cells on the right, nearest cell first.  From the start all steps are followed; a cell that
comes into view may be any cell that extends a word seen farther out before.  When the head leaves the visited cells it
must be in state E; the next three steps then write 1 1 1 and turn back, and they count as one step.
"""
import collections
import sys

M = "1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE"
NL, NR = 6, 5
T = {}
for i, t in enumerate(M.split("_")):
    for r in (0, 1):
        s = t[3 * r:3 * r + 3]
        T["ABCDEF"[i], r] = None if s[0] == "-" else (int(s[0]), s[1], s[2])


def closure():
    """From the event (11, 3): the words farther out on each side, and the situations."""
    lt = [0] * 6 + [0, 1] * 11 + [2] * NL
    ext = (set(), set())
    seen, todo, wait = set(), [], (collections.defaultdict(set), collections.defaultdict(set))

    def push(c):
        if c not in seen:
            seen.add(c)
            todo.append(c)

    def gram(d, g):
        if g not in ext[d]:
            ext[d].add(g)
            for make in list(wait[d][g[:-1]]):
                push(make + (g,) if d else make[:2] + (g,) + make[2:])

    def view(d, key, make):
        """The cells beyond `key` on side d: every word farther out that starts with key."""
        if make not in wait[d][key]:
            wait[d][key].add(make)
            for y in (0, 1, 2):
                if key + (y,) in ext[d]:
                    push(make + (key + (y,),) if d else make[:2] + (key + (y,),) + make[2:])

    for i in range(1, 29):
        gram(0, tuple(lt[i:i + NL]))
    gram(1, (0,) * NR)
    push(("C", 0, tuple(lt[:NL]), (0,) * NR))
    while todo:
        s, h, l, r = todo.pop()
        t = T[s, h]
        if t is None:
            continue
        w, d, p = t
        if d == "R":
            gram(0, l)
            view(1, r[1:], (p, r[0], ((w,) + l)[:NL]))
        elif l[0] == 2:
            assert p == "E", (s, h, l, r)
            gram(0, l)
            gram(1, r)
            gram(1, ((w,) + r)[:NR])
            push(("B", 1, ((1,) + l)[:NL], ((1, w) + r)[:NR]))
        else:
            gram(1, r)
            view(0, l[1:], (p, l[0], ((w,) + r)[:NR]))
    return ext, seen


def tree(d):
    ks = sorted(d)

    def go(a, b):
        if a == b:
            return ".e"
        k = (a + b) // 2
        return f"(.n {go(a, k)} {ks[k]} [{', '.join(map(str, sorted(d[ks[k]])))}] {go(k + 1, b)})"
    return go(0, len(ks))


def wrap(name, term):
    lines, cur = [], f"def {name} : Tree :="
    for tok in term.split(" "):
        if len(cur) + len(tok) > 118:
            lines.append(cur)
            cur = " "
        cur += " " + tok
    return "\n".join(lines + [cur])


def main():
    ext, seen = closure()
    code = lambda w, b: sum(c * b ** i for i, c in enumerate(w))  # noqa: E731
    by = collections.defaultdict(lambda: collections.defaultdict(set))
    for s, h, l, r in seen:
        by[s, h][code(l, 3)].add(code(r, 2))
    print(f"""import Machine
import TM.Untouched

/-! The certificate of `Thirds.lean`: {len(seen):,} situations, written by `py/thirds_cert.py`; do not edit by hand. -/

namespace H161169.Thirds

open TM.Untouched

/-- Words of {NL} cells (base 3, 2 = never visited) that may occur farther out on the left. -/
def gramsL : List Nat := {sorted(code(g, 3) for g in ext[0])}

/-- Words of {NR} cells (base 2) that may occur farther out on the right. -/
def gramsR : List Nat := {sorted(code(g, 2) for g in ext[1])}
""")
    for (s, h), d in sorted(by.items()):
        print(wrap(f"conf{s}{h}", tree(d)) + "\n")
    print("/-- For each state and head cell the pairs (left word, right word). -/\ndef conf : St → Bool → Tree")
    for s in "ABCDEF":
        for h in (0, 1):
            print(f"  | .{s}, {'true' if h else 'false'} => " + (f"conf{s}{h}" if (s, h) in by else ".e"))
    print("\nend H161169.Thirds")
    sys.stderr.write(f"{len(seen)} situations, {len(ext[0])} and {len(ext[1])} words\n")


if __name__ == "__main__":
    main()
