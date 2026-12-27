#!/usr/bin/env python3
"""The lists of gaps at the starts of the stages of 1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---, by the token simulator.

Same output as `../c/stage lists N`, which computes them in another way (it follows the digits as one binary number).

usage: stages.py N | diff - <(../c/stage lists N)      N = 40 takes some seconds, 51 about a minute
"""
import sys
from itertools import groupby

from tokens import jump, room, start, step


def run(last):
    f, _ = start()
    number = 0
    while True:
        t = room(f)
        if t:
            jump(f, t)
        if not f.D and f.e % 2 == 0:
            parts = []
            for g, group in groupby(f.L):
                c = len(list(group))
                parts.append(f" {g}^{c}" if c > 1 else f" {g}")
            print(f"stage {number} width {f.e // 2 - 1} n {f.n} gaps{''.join(parts)}", flush=True)
            if number == last:
                return
            number += 1
        step(f)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    run(int(sys.argv[1]))
