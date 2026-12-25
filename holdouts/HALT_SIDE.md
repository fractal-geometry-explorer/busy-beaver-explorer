# Holdouts that can only halt on untouched tape

Written by `tools/haltside/run.py`. For each of the 458 open holdouts, `tools/haltside/haltside.cpp` asks: if the run from
blank tape halts, must it be on a cell the head has never visited? **75 machines pass.** For them the answer is proved by a finite
closed set of local situations. `tools/lean/TM/Untouched.lean` proves the method for any machine;
`tools/haltside/lean_cert.py` writes certificates, and `lean/Untouched.lean` is such a proof for 21 machines (the others are computed). A halt then needs the head to come to the named end of the visited
tape in the halting state.

The other machines are not settled either way: with 2 to 14 cells on each side the closure meets a halt on a visited cell,
which may or may not really occur, or grows past 4,000,000 situations. Widths 15 to 24, with at most 12 seconds per machine, added no machine.

The visits are measured in the first 1,000,000,000 steps. Machines are sorted by how rarely the head touches new tape on the halting
side. A small number in "new cells" means few chances to halt; it is not by itself an estimate of the odds, because the state on arrival matters too.

- **side**: where a halt is possible (L left, R right); two numbers in a column are for L and R
- **n**, **situations**: cells kept on each side, and size of the closed set
- **last new cell**: step at which the head last touched new tape on that side
- **new cells**, **nearest**: new cells on that side, and the smallest distance of the head from that end, both in the second half of the run
- **width**: cells visited in all
- **odds**: the outlook recorded in the machine's `status.json`

`tools/haltside/check.py` repeats the closures with a separate Python program and tests the method on random halting machines.

| machine | side | n | situations | last new cell | new cells | nearest | width | odds |
|---|---|---|---|---|---|---|---|---|
| `1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD` | R | 2 | 117 | 321 | 0 | 20,195 | 61,750 | negligible |
| `1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA` | R | 2 | 84 | 385 | 0 | 80 | 60,039 | negligible |
| `1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC` | L | 3 | 310 | 7,546 | 0 | 36 | 36,625 | probably-halts-unreachable |
| `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC` | R | 3 | 312 | 28,529 | 0 | 126 | 36,723 | probably-halts-unreachable |
| `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` | R | 2 | 114 | 58,455 | 0 | 306 | 49,446 | probably-halts-unreachable |
| `1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC` | L | 4 | 688 | 234,511 | 0 | 648 | 45,452 | unknown |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD` | R | 4 | 1,191 | 6,118,529 | 0 | 2,622 | 39,306 | probably-halts-unreachable |
| `1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB` | L | 2 | 106 | 9,477,913 | 0 | 4,634 | 59,010 | negligible |
| `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` | R | 4 | 932 | 26,891,824 | 0 | 155,836 | 317,889 | negligible |
| `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` | L | 2 | 122 | 262,207,789 | 0 | 0 | 2,930 | negligible |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | R | 2 | 110 | 268,375,869 | 0 | 0 | 2,938 | negligible |
| `1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC` | L | 2 | 120 | 301,615,333 | 0 | 452 | 4,166 | negligible |
| `1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD` | R | 2 | 138 | 344,342,067 | 0 | 763 | 31,044 | negligible |
| `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF` | L | 2 | 133 | 409,501,037 | 0 | 7,153 | 42,663 | negligible |
| `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF` | L | 2 | 128 | 410,585,702 | 0 | 7,153 | 42,664 | negligible |
| `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC` | R | 2 | 117 | 442,705,410 | 0 | 46 | 330 | unknown |
| `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB` | L | 2 | 154 | 470,850,917 | 0 | 762 | 26,681 | negligible |
| `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | L | 2 | 135 | 570,398,386 | 1 | 0 | 47,418 | negligible |
| `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | L | 2 | 135 | 798,083,303 | 1 | 0 | 41,952 | negligible |
| `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD` | R | 5 | 788 | 667,076,856 | 3 | 0 | 35,203 | negligible |
| `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC` | L | 2 | 155 | 918,242,957 | 3 | 0 | 21,646 | negligible |
| `1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA` | R | 3 | 242 | 707,127,963 | 4 | 0 | 62,542 | negligible |
| `1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC` | R | 3 | 211 | 922,240,391 | 4 | 0 | 42,310 | negligible |
| `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` | L | 2 | 162 | 802,093,775 | 5 | 0 | 20,414 | negligible |
| `1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB` | L | 4 | 780 | 993,831,345 | 25 | 0 | 6,579 | probably-halts-unreachable |
| `1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB` | L | 4 | 868 | 994,107,436 | 32 | 0 | 6,721 | probably-halts-unreachable |
| `1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC` | L | 5 | 5,803 | 993,047,219 | 41 | 0 | 4,093 | probably-halts-unreachable |
| `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` | L | 2 | 127 | 955,108,327 | 70 | 0 | 5,303 | probably-halts-reachable |
| `1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA` | R | 3 | 287 | 994,945,349 | 128 | 0 | 4,709 | probably-halts-unreachable |
| `1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB` | R | 2 | 140 | 999,185,396 | 209 | 0 | 4,003 | unlikely |
| `1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB` | L, R | 8 | 17,000 | 996,835,465; 996,565,869 | 270; 206 | 0; 0 | 2,359; 2,359 | unknown |
| `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD` | R | 2 | 179 | 999,215,768 | 294 | 0 | 4,302 | probably-halts-reachable |
| `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` | R | 2 | 101 | 996,804,880 | 384 | 0 | 4,094 | negligible |
| `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE` | R | 2 | 91 | 995,883,898 | 428 | 0 | 4,148 | negligible |
| `1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE` | R | 2 | 109 | 998,665,502 | 450 | 0 | 4,184 | negligible |
| `1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE` | R | 2 | 120 | 997,978,672 | 466 | 0 | 4,178 | negligible |
| `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA` | R | 2 | 129 | 929,257,519 | 783 | 0 | 38,776 | unknown |
| `1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD` | L | 4 | 1,341 | 999,702,835 | 843 | 0 | 3,249 | negligible |
| `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA` | L | 2 | 116 | 992,089,643 | 1,044 | 0 | 37,589 | unknown |
| `1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC` | R | 3 | 377 | 999,872,742 | 1,698 | 0 | 34,257 | negligible |
| `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` | L | 5 | 1,270 | 997,559,582 | 1,883 | 0 | 31,638 | unknown |
| `1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE` | L | 2 | 159 | 999,653,825 | 4,185 | 0 | 49,297 | unknown |
| `1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE` | L | 2 | 160 | 999,898,264 | 4,206 | 0 | 49,311 | unknown |
| `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` | R | 2 | 176 | 999,937,556 | 4,366 | 0 | 44,567 | unknown |
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` | L | 2 | 150 | 999,790,164 | 4,610 | 0 | 19,947 | unknown |
| `1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA` | L | 2 | 159 | 997,268,481 | 5,069 | 0 | 48,898 | unknown |
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF` | L | 2 | 144 | 999,966,083 | 5,378 | 0 | 23,775 | unknown |
| `1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD` | R | 2 | 160 | 999,891,069 | 5,821 | 0 | 37,187 | unlikely |
| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | R | 5 | 2,616 | 999,966,276 | 6,305 | 0 | 24,723 | unknown |
| `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` | R | 4 | 795 | 768,025,455 | 6,930 | 0 | 45,722 | unknown |
| `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` | R | 2 | 149 | 999,981,127 | 6,986 | 0 | 28,376 | negligible |
| `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | L | 2 | 103 | 999,945,958 | 7,107 | 0 | 25,918 | probably-halts-unreachable |
| `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` | L | 2 | 115 | 999,980,058 | 7,526 | 0 | 29,502 | probably-halts-unreachable |
| `1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA` | L | 2 | 177 | 999,888,927 | 7,768 | 0 | 41,072 | unlikely |
| `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` | L | 2 | 131 | 999,944,646 | 8,162 | 0 | 32,027 | negligible |
| `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` | R | 2 | 134 | 999,951,926 | 8,172 | 0 | 25,637 | negligible |
| `1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE` | L | 8 | 14,249 | 999,662,336 | 8,535 | 0 | 29,507 | unknown |
| `1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA` | R | 4 | 809 | 999,904,358 | 8,919 | 0 | 31,855 | negligible |
| `1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC` | R | 2 | 150 | 999,935,440 | 9,040 | 0 | 30,011 | unknown |
| `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` | R | 2 | 165 | 992,928,131 | 9,120 | 0 | 56,258 | unknown |
| `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` | L | 2 | 121 | 999,908,539 | 9,314 | 0 | 32,377 | negligible |
| `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB` | L | 2 | 171 | 999,940,443 | 9,552 | 0 | 32,607 | negligible |
| `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` | R | 2 | 170 | 999,944,026 | 9,552 | 0 | 32,607 | negligible |
| `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | R | 2 | 146 | 999,984,694 | 9,744 | 0 | 35,289 | unknown |
| `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB` | L | 8 | 14,466 | 999,974,321 | 9,863 | 0 | 37,049 | unknown |
| `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` | L | 2 | 161 | 999,993,153 | 9,998 | 0 | 28,387 | negligible |
| `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` | L | 2 | 143 | 992,550,242 | 10,704 | 0 | 47,969 | unknown |
| `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | R | 2 | 116 | 999,994,894 | 11,561 | 0 | 34,174 | negligible |
| `1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC` | R | 2 | 177 | 999,701,011 | 12,331 | 0 | 42,858 | unlikely |
| `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA` | L | 2 | 182 | 999,982,054 | 12,599 | 0 | 44,865 | negligible |
| `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA` | R | 2 | 166 | 999,945,777 | 12,777 | 0 | 58,449 | unlikely |
| `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` | R | 3 | 249 | 999,977,070 | 13,061 | 0 | 42,338 | probably-halts-unreachable |
| `1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD` | L | 4 | 880 | 999,957,042 | 18,411 | 0 | 49,386 | negligible |
| `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` | R | 2 | 107 | 999,975,603 | 33,632 | 0 | 91,588 | unknown |
| `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA` | R | 2 | 90 | 999,949,463 | 44,124 | 0 | 105,361 | probably-halts-unreachable |
