# Zone-law screen of the 608 holdouts

Made by `tools/zonelaw/report.py` from `results.jsonl` (`zonelaw.py` at 10^8 steps per machine). A law is *strong* when at least 20 pairs and 40% of the pairs fit it; weak laws need a check by hand. See README.md for what the columns mean and what was checked.

| best law found | machines |
|---|---|
| scale | 2 |
| counter | 5 |
| shift | 42 |
| periodic | 2 |
| static | 0 |
| none | 557 |

## Scale laws (p/q not a power of the base)

| machine | tokens | visits | lag | reading | law | fit | zone digits | strength |
|---|---|---|---|---|---|---|---|---|
| 1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA--- | 00/10/01 | R | 2 | F msb-right | 13 x' = 3 x + m, m in {23/6, 7/6} | 10/29 | 94 | weak |
| 1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA--- | 00/10/01 | R | 2 | F msb-right | 15 x' = 1 x + m, m in {13/6, 29/6} | 10/29 | 94 | weak |
| 1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA--- | 00/10/01 | R | 2 | F msb-right | 16 x' = 1 x + m, m in {31/6, 7/3} | 10/29 | 94 | weak |
| 1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD | 1001/1101 | R | 1 | Z msb-left | 3 b = 1 a + c (mod 2^K), c in {0} | 199/199 | 719 | strong |
| 1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD | 1001/1101 | RL | 1 | Z msb-left | 3 b = 1 a + c (mod 2^K), c in {0} | 175/175 | 719 | strong |
| 1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD | 0110/0111 | R | 1 | F msb-left | 6 x' = 1 x + m, m in {1/4, 3/2, 4} | 90/199 | 719 | strong |

## Counters (p = q, nonzero constant)

| machine | tokens | visits | lag | reading | law | fit | zone digits | strength |
|---|---|---|---|---|---|---|---|---|
| 1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA | 10/110 | R | 1 | F msb-right | 1 x' = 1 x + m, m in {-1/2, 1/2, 7/12} | 94/199 | 10230 | strong |
| 1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA | 10/110 | RL | 1 | Z msb-left | 1 b = 1 a + c (mod 2^K), c in {-1} | 51/110 | 10230 | strong |
| 1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA | 10/110 | RL | 1 | F msb-right | 1 x' = 1 x + m, m in {-1/2} | 51/110 | 10230 | strong |
| 1RB1LA_1LA1RC_1RD0RB_1LE1LD_---1LF_1RA0LF | 01/11 | RL | 1 | Z msb-right | 1 b = 1 a + c (mod 2^K), c in {2, 4, 8, 16} | 10/16 | 73 | weak |
| 1RB1LA_1LA1RC_1RD0RB_1LE1LD_---1LF_1RA0LF | 01/11 | R | 1 | Z msb-right | 1 b = 1 a + c (mod 2^K), c in {2, 4, 8, 16} | 10/19 | 73 | weak |
| 1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF | 10/11 | R | 2 | Z msb-left | 1 b = 1 a + c (mod 2^K), c in {-10, -2, 6} | 99/198 | 6993 | strong |
| 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA | 011/1011 | R | 1 | F msb-right | 1 x' = 1 x + m, m in {-3/4, 1/2} | 117/197 | 31 | strong |
| 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA | 011/1011 | RL | 1 | F msb-right | 1 x' = 1 x + m, m in {-3/4, 1/2} | 117/197 | 31 | strong |
| 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC | 110/1110 | R | 1 | F msb-right | 1 x' = 1 x + m, m in {1/4} | 74/141 | 24 | strong |
| 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC | 110/1110 | RL | 1 | F msb-right | 1 x' = 1 x + m, m in {1/4} | 74/141 | 24 | strong |

## Shifts only (p/q a power of the base)

| machine | tokens | visits | lag | reading | law | fit | zone digits | strength |
|---|---|---|---|---|---|---|---|---|
| 1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA--- | 01/10/11 | RL | 1 | Z msb-left | 1 b = 9 a + c (mod 3^K), c in {-4} | 11/28 | 62 | weak |
| 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD | 10/11 | R | 1 | F msb-right | 1 x' = 8 x + m, m in {-31/4, -5/12, -5/2, -7} | 11/17 | 4542 | weak |
| 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD | 10/11 | RL | 1 | F msb-right | 1 x' = 8 x + m, m in {-31/4, -5/12, -5/2, -7} | 11/17 | 0 | weak |
| 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA | 1/10 | R | 1 | Z msb-left | 1 b = 2 a + c (mod 2^K), c in {-11} | 75/199 | 42 | weak |
| 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA | 1/10 | RL | 1 | Z msb-left | 1 b = 2 a + c (mod 2^K), c in {-11} | 75/199 | 42 | weak |
| 1RB0RE_1RC0RA_0LD0LB_0LA1LE_1LC1LF_0LA--- | 010/10101 | R | 2 | F msb-left | 1 x' = 2 x + m, m in {-1, 0} | 51/90 | 4237 | strong |
| 1RB0RE_1RC0RA_0LD0LB_0LA1LE_1LC1LF_0LA--- | 010/10101 | R | 2 | Z msb-right | 2 b = 1 a + c (mod 2^K), c in {-1, 0} | 51/90 | 4237 | strong |
| 1RB0LF_1RC0RB_0RD1LE_0LE0RA_1LC1LA_0LD--- | 0010/0100 | RL | 1 | Z msb-left | 1 b = -2 a + c (mod 2^K), c in {-2, -1} | 68/154 | 0 | strong |
| 1RB0LF_1RC0RB_0RD1LE_0LE0RA_1LC1LA_0LD--- | 0010/0100 | RL | 1 | F msb-right | 2 x' = -1 x + m, m in {1, 2} | 68/154 | 0 | strong |
| 1RB0LF_1RC0RB_0RD1LE_0LE0RA_1LC1LA_0LD--- | 0010/0100 | R | 1 | Z msb-left | 1 b = -2 a + c (mod 2^K), c in {-2, -1} | 68/156 | 911 | strong |
| 1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC | 110/1110 | R | 1 | F msb-left | 1 x' = 2 x + m, m in {-1, -1/2, 0} | 95/199 | 4187 | strong |
| 1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC | 110/1110 | R | 1 | Z msb-right | 2 b = 1 a + c (mod 2^K), c in {-1, 0, 1} | 95/199 | 4187 | strong |
| 1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC | 110/1110 | RL | 1 | F msb-left | 1 x' = 2 x + m, m in {-1, -1/2, 0} | 31/68 | 0 | strong |
| 1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD | 010/101/111 | R | 1 | Z msb-left | 1 b = 3 a + c (mod 3^K), c in {2} | 10/19 | 49 | weak |
| 1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD | 010/101/111 | R | 1 | F msb-right | 3 x' = 1 x + m, m in {2} | 10/19 | 49 | weak |
| 1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD--- | 1/101 | RL | 1 | F msb-right | 2 x' = 1 x + m, m in {1/2} | 18/44 | 158 | weak |
| 1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD--- | 1/101 | R | 1 | F msb-right | 2 x' = 1 x + m, m in {1/2} | 18/51 | 158 | weak |
| 1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD--- | 01/10/11 | RL | 1 | F msb-right | 3 x' = 1 x + m, m in {2} | 14/41 | 119 | weak |
| 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE | 101/01010 | R | 2 | Z msb-left | 1 b = 2 a + c (mod 2^K), c in {0, 1} | 10/25 | 137 | weak |
| 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE | 101/01010 | R | 2 | F msb-right | 2 x' = 1 x + m, m in {0, 1} | 10/25 | 137 | weak |
| 1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE | 0101/1010 | L | 2 | F msb-left | 2 x' = 1 x + m, m in {1} | 14/32 | 68 | weak |
| 1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE | 0101/1010 | L | 2 | Z msb-right | 1 b = 2 a + c (mod 2^K), c in {1} | 14/32 | 68 | weak |
| 1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA--- | 01/11 | R | 1 | F msb-right | 2 x' = 1 x + m, m in {1} | 31/63 | 108 | strong |
| 1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA--- | 01/11 | RL | 1 | F msb-right | 2 x' = 1 x + m, m in {1} | 26/58 | 108 | strong |
| 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA--- | 10/11010 | R | 1 | F msb-left | 1 x' = 2 x + m, m in {0} | 22/64 | 873 | weak |
| 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA--- | 10/11010 | R | 1 | Z msb-right | 2 b = 1 a + c (mod 2^K), c in {0} | 22/64 | 873 | weak |
| 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA--- | 10/11010 | RL | 1 | F msb-left | 1 x' = 2 x + m, m in {0} | 22/64 | 0 | weak |
| 1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB--- | 010/101 | R | 1 | Z msb-left | 2 b = 1 a + c (mod 2^K), c in {-1, 0} | 28/90 | 6850 | weak |
| 1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB--- | 010/101 | R | 1 | F msb-right | 1 x' = 2 x + m, m in {-1, 0} | 28/90 | 6850 | weak |
| 1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB--- | 010/101 | RL | 1 | Z msb-left | 2 b = 1 a + c (mod 2^K), c in {-1, 0} | 28/90 | 0 | weak |
| 1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC | 10/11 | R | 1 | F msb-left | 1 x' = -8 x + m, m in {3} | 62/199 | 3190 | weak |
| 1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC | 10/11 | R | 1 | Z msb-right | 8 b = -1 a + c (mod 2^K), c in {-6} | 62/199 | 3190 | weak |
| 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB | 1/101 | RL | 1 | F msb-right | 2 x' = 1 x + m, m in {1/2} | 21/47 | 194 | strong |
| 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB | 1/101 | R | 1 | F msb-right | 2 x' = 1 x + m, m in {1/2} | 27/66 | 194 | strong |
| 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB | 1/101 | RL | 1 | Z msb-left | 1 b = 2 a + c (mod 2^K), c in {2} | 19/47 | 194 | weak |
| 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA--- | 010101/101010 | L | 1 | F msb-left | 2 x' = -1 x + m, m in {1, 2} | 45/45 | 0 | strong |
| 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA--- | 010101/101010 | L | 1 | Z msb-right | 1 b = -2 a + c (mod 2^K), c in {-2, -1} | 19/45 | 0 | weak |
| 1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB--- | 01/11 | L | 1 | F msb-right | 1 x' = -8 x + m, m in {17/3, 3} | 63/199 | 2931 | weak |
| 1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB--- | 01/11 | L | 1 | Z msb-left | 8 b = -1 a + c (mod 2^K), c in {-6} | 61/199 | 2931 | weak |
| 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB | 1/10 | L | 1 | F msb-left | 2 x' = 1 x + m, m in {1} | 32/79 | 198 | strong |
| 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB | 1/10 | RL | 1 | F msb-left | 2 x' = 1 x + m, m in {1} | 32/93 | 198 | weak |
| 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB | 1/10 | L | 1 | Z msb-right | 1 b = 2 a + c (mod 2^K), c in {1} | 26/79 | 198 | weak |
| 1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LB--- | 010/0101 | R | 2 | F msb-left | 1 x' = 4 x + m, m in {-2, 0} | 15/35 | 73 | weak |
| 1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LB--- | 010/0101 | R | 2 | F msb-left | 4 x' = 1 x + m, m in {0, 2} | 12/35 | 73 | weak |
| 1RB1RE_0RC0RF_1LC1RD_1RA0LE_0RA0LD_0RA--- | 01/10/11 | RL | 1 | Z msb-left | 1 b = 3 a + c (mod 3^K), c in {2, 12} | 75/198 | 8430 | weak |
| 1RB1RE_0RC0RF_1LC1RD_1RA0LE_0RA0LD_0RA--- | 01/10/11 | R | 1 | Z msb-left | 1 b = 3 a + c (mod 3^K), c in {2, 12} | 75/199 | 8430 | weak |
| 1RB1RE_0RC0RF_1LC1RD_1RA0LE_0RA0LD_0RA--- | 1/10 | RL | 1 | Z msb-left | 1 b = 4 a + c (mod 2^K), c in {-3} | 69/198 | 9520 | weak |
| 1RB1RF_0RC0LB_1LD1RE_1LB1RF_---0RF_1RD0RA | 0/1 | R | 1 | Z msb-left | 1 b = 4 a + c (mod 2^K), c in {3} | 133/199 | 1760 | strong |
| 1RB1RF_0RC0LB_1LD1RE_1LB1RF_---0RF_1RD0RA | 0/1 | R | 1 | F msb-right | 4 x' = 1 x + m, m in {3} | 133/199 | 1760 | strong |
| 1RB1RF_0RC0LB_1LD1RE_1LB1RF_---0RF_1RD0RA | 0/1 | RL | 1 | F msb-right | 4 x' = 1 x + m, m in {3, 3/2} | 134/341 | 1760 | weak |
| 1RB0RF_1LC1RA_0RD0LC_1LB1RE_---0RA_1RC1RA | 0/1 | R | 1 | Z msb-left | 1 b = 4 a + c (mod 2^K), c in {3} | 136/199 | 1784 | strong |
| 1RB0RF_1LC1RA_0RD0LC_1LB1RE_---0RA_1RC1RA | 0/1 | R | 1 | F msb-right | 4 x' = 1 x + m, m in {3} | 136/199 | 1784 | strong |
| 1RB0RF_1LC1RA_0RD0LC_1LB1RE_---0RA_1RC1RA | 0/1 | RL | 1 | Z msb-left | 1 b = 4 a + c (mod 2^K), c in {3} | 136/343 | 1784 | weak |
| 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB--- | 0/1 | R | 1 | Z msb-left | 1 b = 16 a + c (mod 2^K), c in {7} | 80/199 | 2053 | strong |
| 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB--- | 0/1 | R | 1 | F msb-right | 16 x' = 1 x + m, m in {14} | 80/199 | 2053 | strong |
| 1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC | 0001/1000/1111 | R | 2 | F msb-right | 1 x' = 3 x + m, m in {0} | 16/28 | 34 | weak |
| 1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC | 0001/1000/1111 | R | 2 | Z msb-left | 3 b = 1 a + c (mod 3^K), c in {0} | 14/28 | 34 | weak |
| 1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC--- | 01/10/11 | RL | 1 | Z msb-left | 1 b = 3 a + c (mod 3^K), c in {2} | 22/38 | 116 | strong |
| 1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC--- | 01/10/11 | RL | 1 | F msb-right | 3 x' = 1 x + m, m in {2} | 22/38 | 116 | strong |
| 1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC--- | 01/10/11 | R | 1 | Z msb-left | 1 b = 3 a + c (mod 3^K), c in {2} | 22/51 | 116 | strong |
| 1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA--- | 0101/1010 | L | 1 | F msb-left | 2 x' = -1 x + m, m in {1, 2} | 18/33 | 0 | weak |
| 1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA--- | 0101/1010 | L | 1 | Z msb-right | 1 b = -2 a + c (mod 2^K), c in {-2, -1} | 18/33 | 0 | weak |
| 1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA--- | 010101/101010 | L | 1 | F msb-right | 1 x' = -1 x + m, m in {1} | 16/35 | 38 | weak |
| 1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LB--- | 010/10101 | L | 1 | Z msb-right | 2 b = 1 a + c (mod 2^K), c in {-2, -1, 0} | 11/32 | 587 | weak |
| 1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LB--- | 010/10101 | L | 1 | Z msb-right | 1 b = 8 a + c (mod 2^K), c in {2, 4, 5, 10} | 11/32 | 587 | weak |
| 1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA--- | 0/1 | R | 1 | F msb-right | 16 x' = 1 x + m, m in {14} | 72/199 | 2058 | weak |
| 1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA--- | 0/1 | R | 1 | Z msb-left | 1 b = 16 a + c (mod 2^K), c in {7} | 71/199 | 2058 | weak |
| 1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB | 01/0010 | RL | 1 | F msb-left | 2 x' = 1 x + m, m in {1} | 113/197 | 0 | strong |
| 1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB | 01/0010 | RL | 1 | Z msb-right | 1 b = 2 a + c (mod 2^K), c in {1} | 113/197 | 0 | strong |
| 1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB | 01/0010 | L | 1 | F msb-left | 2 x' = 1 x + m, m in {1} | 114/199 | 3786 | strong |
| 1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA--- | 101110/111011 | R | 1 | Z msb-right | 4 b = 1 a + c (mod 2^K), c in {-3, -1, 2, 9} | 10/33 | 2899 | weak |
| 1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA--- | 101110/111011 | RL | 1 | Z msb-right | 4 b = 1 a + c (mod 2^K), c in {-3, -1, 2, 9} | 10/33 | 0 | weak |
| 1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD--- | 10/0100 | RL | 1 | Z msb-left | 1 b = 2 a + c (mod 2^K), c in {1} | 80/197 | 0 | strong |
| 1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD--- | 10/0100 | RL | 1 | F msb-right | 2 x' = 1 x + m, m in {1} | 80/197 | 0 | strong |
| 1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD--- | 10/0100 | R | 1 | Z msb-left | 1 b = 2 a + c (mod 2^K), c in {1} | 80/199 | 3690 | strong |
| 1RB0RA_0RC1LD_0LD0RE_1LB1LE_1RA0LF_0LC--- | 0100/1000 | RL | 1 | Z msb-left | 1 b = -2 a + c (mod 2^K), c in {-1, 1, 2, 6} | 34/85 | 1340 | strong |
| 1RB0RA_0RC1LD_0LD0RE_1LB1LE_1RA0LF_0LC--- | 0100/1000 | RL | 1 | F msb-right | 2 x' = -1 x + m, m in {2, 5/2, 5/4} | 34/85 | 1340 | strong |
| 1RB0RA_0RC1LD_0LD0RE_1LB1LE_1RA0LF_0LC--- | 0100/1000 | R | 1 | Z msb-left | 1 b = -2 a + c (mod 2^K), c in {-1, 1, 2, 6} | 35/89 | 1340 | weak |
| 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA | 0/1 | L | 1 | F msb-left | 16 x' = 1 x + m, m in {15} | 10/32 | 9060 | weak |
| 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA | 0/1 | L | 1 | Z msb-right | 1 b = 16 a + c (mod 2^K), c in {15} | 10/32 | 9060 | weak |
| 1RB1LE_0RC1RA_0LD0RB_1LA1LF_0LC1RF_---0LA | 00/10/11 | RL | 1 | F msb-right | 3 x' = 1 x + m, m in {4/3} | 43/74 | 180 | strong |
| 1RB1LE_0RC1RA_0LD0RB_1LA1LF_0LC1RF_---0LA | 0/11 | R | 1 | F msb-right | 2 x' = 1 x + m, m in {1} | 15/26 | 33 | weak |
| 1RB1LE_0RC1RA_0LD0RB_1LA1LF_0LC1RF_---0LA | 01/10/11 | R | 1 | F msb-right | 3 x' = 1 x + m, m in {2} | 51/91 | 179 | strong |
| 1RB1RF_0RC0RE_0RD1RA_1LE0LA_1LB0LD_0RD--- | 010/10101 | L | 1 | Z msb-left | 2 b = 1 a + c (mod 2^K), c in {-1, 0} | 24/51 | 190 | strong |
| 1RB1RF_0RC0RE_0RD1RA_1LE0LA_1LB0LD_0RD--- | 010/10101 | L | 1 | F msb-right | 1 x' = 2 x + m, m in {-1, 0} | 24/51 | 190 | strong |
| 1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA--- | 0/1 | RL | 1 | F msb-right | 8 x' = 1 x + m, m in {6} | 27/75 | 208 | weak |
| 1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA--- | 0/1 | RL | 1 | Z msb-left | 1 b = 8 a + c (mod 2^K), c in {3} | 24/75 | 208 | weak |
| 1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA--- | 0/1 | RL | 1 | F msb-right | 4 x' = 1 x + m, m in {2} | 24/75 | 208 | weak |
| 1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC | 101/110/111 | R | 1 | Z msb-left | 1 b = 9 a + c (mod 3^K), c in {6} | 54/159 | 103 | weak |
| 1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC | 101/110/111 | R | 1 | F msb-right | 9 x' = 1 x + m, m in {2} | 54/159 | 103 | weak |
| 1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC | 101/110/111 | RL | 1 | Z msb-left | 1 b = 9 a + c (mod 3^K), c in {6} | 54/159 | 103 | weak |
| 1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD | 1/01010 | L | 2 | F msb-left | 4 x' = 1 x + m, m in {-1/4, 1, 5/4} | 18/23 | 33 | weak |
| 1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD | 1/01010 | RL | 2 | F msb-left | 4 x' = 1 x + m, m in {1, 5/4} | 17/22 | 33 | weak |
| 1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA | 1/01010 | L | 2 | F msb-left | 4 x' = 1 x + m, m in {1, 5/4} | 13/15 | 31 | weak |
| 1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA | 1/01010 | RL | 2 | F msb-left | 4 x' = 1 x + m, m in {1, 5/4} | 13/15 | 31 | weak |
| 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA--- | 10/11 | RL | 1 | F msb-right | 4 x' = 1 x + m, m in {1, 7/2} | 11/19 | 81 | weak |
| 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA--- | 10/11 | RL | 1 | F msb-right | 8 x' = 1 x + m, m in {3} | 10/19 | 81 | weak |
| 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA--- | 10/11 | R | 1 | F msb-right | 4 x' = 1 x + m, m in {1, 7/2} | 11/22 | 81 | weak |
| 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB | 0/1 | L | 1 | F msb-left | 16 x' = 1 x + m, m in {14} | 70/199 | 2112 | weak |
| 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB | 0/1 | L | 1 | Z msb-right | 1 b = 16 a + c (mod 2^K), c in {7} | 70/199 | 2112 | weak |
| 1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB | 0101/1010 | L | 1 | F msb-right | 1 x' = -2 x + m, m in {2} | 18/36 | 30 | weak |
| 1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB | 0101/1010 | L | 1 | F msb-right | 1 x' = -1 x + m, m in {1} | 18/36 | 30 | weak |

## Periodic ends only (the digits repeat every 2 to 4 visits)

| machine | tokens | visits | lag | reading | law | fit | zone digits | strength |
|---|---|---|---|---|---|---|---|---|
| 1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD | 1/101 | R | 1 | Z msb-left | 1 b = -1 a + c (mod 2^K), c in {-12, -11} | 13/34 | 19619 | weak |
| 1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD | 1/101 | RL | 1 | Z msb-left | 1 b = -1 a + c (mod 2^K), c in {-12, -11} | 12/33 | 0 | weak |
| 1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD | 1/101 | RL | 1 | Z msb-left | 16 b = 1 a + c (mod 2^K), c in {-4} | 11/33 | 0 | weak |
| 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD | 11/100 | R | 2 | Z msb-left | 4 b = 1 a + c (mod 2^K), c in {0, 11} | 44/90 | 8027 | strong |
| 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD | 11/100 | R | 2 | F msb-right | 1 x' = 4 x + m, m in {-1, 0} | 44/90 | 8027 | strong |
| 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD | 11/100 | RL | 2 | Z msb-left | 4 b = 1 a + c (mod 2^K), c in {0, 11} | 44/90 | 0 | strong |
