# One side of the tape exact, the other by its nearest cells
`pushdown.cpp` looks for a closed set of tapes from blank tape in which one side of the head is kept exactly, however long, and
of the other side only the nearest cells (a window of K cells with the head, and which cell may follow which window, as in an
n-gram closure). The exact side is a stack, so all stacks that can stand under a window are found as a finite automaton
(pushdown reachability). For the same K this is stronger than an n-gram closure with both sides cut.

**Nothing is settled.** On 448 open machines, both sides, K = 2 to 17: 879 of the 896 cases were run. In 878 the set holds a halt for every K, and
one stopped at 4*10^7 edges for K = 16 with halts for every smaller K. So a proof for these machines that keeps one side exactly
needs to know more about the other side than its nearest 16 cells.

```sh
g++ -O2 -o /tmp/pushdown tools/pushdown/pushdown.cpp && echo "1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE R" | /tmp/pushdown 2 14 4e7
```
The letter names the side known by its nearest cells. As a check, the program settles easy machines and none of the 54 machines known to halt.
