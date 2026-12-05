Runs compared: 317. Runs with any disagreeing point: 0. Points that agree: 9292.

- Runs with at least one agreeing point: 272.
- Runs where the Lean simulator matched the engine at the deepest point the engine reached: 86.
- Runs where an agreeing point is within a factor 10 of the claimed depth: 67.
- Deepest agreeing point: 10^136,362 steps.

| Machine | Engine | Run | Claim | Engine reached | Points (Lean / direct) | Deepest agreeing | Disagreeing |
|---|---|---|---|---|---|---|---|
| `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` | regaccel.py |  | 10^179 | 10^154 | 2 / 2 | 10^8 | 0 |
| `1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD` | regaccel.py |  | 10^15 | 10^13 | 6 / 5 | 10^10 | 0 |
| `1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC` | rleaccel.cpp | 0 | 10^12 | 10^12 | 0 / 4 | 10^10 | 0 |
| `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` | regaccel.py |  | 10^210,185 | 10^73,081 | 13 / 1 | 10^29,383 | 0 |
| `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` | rleaccel_auto.py | 0 | 10^49,072 | 10^49,072 | 64 / 4 | 10^47,431 | 0 |
| `1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA` | rleaccel_auto.py | 0 | 10^11,595 | 10^11,595 | 6 / 6 | 10^4 | 0 |
| `1RB---_0RC0RD_1LD1RB_0LE0LC_1RA0LF_1LD1LE` | rleaccel.cpp | 0 | 10^23 | 10^23 | 0 / 0 |  | 0 |
| `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` | regaccel.py |  | 10^299,748 | 10^105,976 | 21 / 1 | 10^61,107 | 0 |
| `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` | rleaccel_rec.py | 0 | 10^116,015 | 10^116,015 | 53 / 4 | 10^90,751 | 0 |
| `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` | rleaccel.cpp | 0 | 10^13 | 10^13 | 0 / 1 | 10^10 | 0 |
| `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` | rleaccel_auto.py | 0 | 10^13 | 10^13 | 8 / 8 | 10^10 | 0 |
| `1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF` | rleaccel_auto.py | 0 | 10^14 | 10^14 | 66 / 7 | 10^14 | 0 |
| `1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF` | regaccel.py |  | 10^15 | 10^3 | 1 / 1 | 10^3 | 0 |
| `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD` | rleaccel_auto.py | 0 | 10^23,341 | 10^23,341 | 47 / 5 | 10^15,901 | 0 |
| `1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC` | rleaccel_auto.py | 0 | 10^14 | 10^14 | 66 / 6 | 10^14 | 0 |
| `1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE` | regaccel.py |  | 10^207,178 | 10^70,533 | 45 / 1 | 10^59,759 | 0 |
| `1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE` | rleaccel.py | 0 | 10^48,458 | 10^48,458 | 66 / 5 | 10^48,458 | 0 |
| `1RB---_1RC0LE_1RD1RF_1LB0LB_0RD0LD_0RC0RA` | rleaccel_auto.py | 0 | 10^12 | 10^12 | 66 / 29 | 10^12 | 0 |
| `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD` | rleaccel_rec.py | 0 | 10^1,214 | 10^1,214 | 8 / 6 | 10^219 | 0 |
| `1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD` | regaccel.py |  | 10^324,388 | 10^114,675 | 8 / 1 | 10^30,790 | 0 |
| `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD` | regaccel.py |  | 10^314 | 10^288 | 1 / 1 | 10^3 | 0 |
| `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA` | rleaccel_auto.py | 0 | 10^16 | 10^16 | 7 / 6 | 10^11 | 0 |
| `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE` | rleaccel_auto.py | 0 | 10^16 | 10^16 | 7 / 6 | 10^10 | 0 |
| `1RB0LA_0RC0LE_0RD1RC_1LD1RE_1LA1RF_---0RB` | rleaccel.cpp | 0 | 10^15 | 10^15 | 0 / 0 |  | 0 |
| `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---` | regaccel.py |  | 10^207,473 | 10^72,816 | 13 / 1 | 10^29,519 | 0 |
| `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---` | rleaccel.py | 0 | 10^54,653 | 10^54,653 | 59 / 5 | 10^48,265 | 0 |
| `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` | rleaccel_auto.py | 0 | 10^49,096 | 10^49,096 | 62 / 4 | 10^45,812 | 0 |
| `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB` | rleaccel_auto.py | 0 | 10^16 | 10^16 | 7 / 6 | 10^11 | 0 |
| `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---` | regaccel.py |  | 10^78,595 | 10^10,620 | 61 / 1 | 10^10,620 | 0 |
| `1RB0LA_1LC0RD_0LD1LA_1LF0RE_1LB1RE_1RD---` | rleaccel.cpp | 0 | 10^16 | 10^15 | 13 / 0 | 10^15 | 0 |
| `1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE` | rleaccel_auto.py | 0 | 10^14 | 10^14 | 66 / 11 | 10^14 | 0 |
| `1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB` | regaccel.py |  | 10^177,574 | 10^58,916 | 16 / 1 | 10^25,701 | 0 |
| `1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC` | regaccel.py |  | 10^7,073 | 10^1,772 | 1 / 1 | 10^6 | 0 |
| `1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---` | regaccel.py |  | 10^35 | 10^13 | 1 / 1 | 10^3 | 0 |
| `1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB` | regaccel.py |  | 10^8 | 10^7 | 9 / 9 | 10^7 | 0 |
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` | rleaccel_auto.py | 0 | 10^10 | 10^10 | 26 / 66 | 10^9 | 0 |
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF` | rleaccel_auto.py | 0 | 10^11 | 10^11 | 26 / 57 | 10^10 | 0 |
| `1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF` | regaccel.py |  | 10^8 | 10^7 | 9 / 9 | 10^7 | 0 |
| `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` | regaccel.py |  | 10^136,781 | 10^3 | 1 / 1 | 10^3 | 0 |
| `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` | rleaccel_rec.py | 0 | 10^75,210 | 10^75,211 | 66 / 4 | 10^75,211 | 0 |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---` | regaccel.py |  | 10^241 | 10^231 | 1 / 1 | 10^2 | 0 |
| `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---` | regaccel.py |  | 10^242 | 10^241 | 1 / 1 | 10^2 | 0 |
| `1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RB---` | regaccel.py |  | 10^241 | 10^231 | 1 / 1 | 10^3 | 0 |
| `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---` | regaccel.py |  | 10^251 | 10^240 | 1 / 1 | 10^3 | 0 |
| `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---` | regaccel.py |  | 10^35 | 10^18 | 1 / 1 | 10^3 | 0 |
| `1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---` | rleaccel_auto.py | 0 | 10^15 | 10^15 | 66 / 14 | 10^15 | 0 |
| `1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---` | regaccel.py |  | 10^175,825 | 10^60,252 | 10 / 1 | 10^14,351 | 0 |
| `1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---` | rleaccel.py | 0 | 10^48,268 | 10^48,268 | 38 / 5 | 10^25,867 | 0 |
| `1RB0LC_1LC0RB_0LE0LD_1LC---_0RA1LF_1LA1LF` | rleaccel_auto.py | 0 | 10^12 | 10^12 | 66 / 38 | 10^12 | 0 |
| `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | regaccel.py |  | 10^130,534 | 10^2 | 1 / 1 | 10^2 | 0 |
| `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | rleaccel_rec.py | 0 | 10^73,642 | 10^73,642 | 66 / 5 | 10^73,642 | 0 |
| `1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE` | regaccel.py |  | 10^116 | 10^108 | 2 / 2 | 10^9 | 0 |
| `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---` | rleaccel_auto.py | 0 | 10^10 | 10^10 | 66 / 66 | 10^10 | 0 |
| `1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---` | regaccel.py |  | 10^57 | 10^11 | 1 / 1 | 10^5 | 0 |
| `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` | rleaccel_auto.py | 0 | 10^17 | 10^17 | 23 / 6 | 10^16 | 0 |
| `1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---` | regaccel.py |  | 10^301,751 | 10^105,425 | 22 / 1 | 10^62,125 | 0 |
| `1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---` | rleaccel_rec.py | 0 | 10^69,794 | 10^69,794 | 66 / 6 | 10^69,794 | 0 |
| `1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF` | regaccel.py |  | 10^218 | 10^214 | 1 / 1 | 10^3 | 0 |
| `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---` | rleaccel.cpp | 0 | 10^10 | 10^10 | 0 / 61 | 10^10 | 0 |
| `1RB0LD_0RC---_0LD0RF_1LE1LD_0LA0RD_0RB1RA` | rleaccel.cpp | 0 | 10^12 | 10^12 | 0 / 4 | 10^10 | 0 |
| `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA` | rleaccel_auto.py | 0 | 10^350 | 10^350 | 66 / 6 | 10^350 | 0 |
| `1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---` | regaccel.py |  | 10^322,058 | 10^112,454 | 8 / 1 | 10^30,525 | 0 |
| `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` | rleaccel_auto.py | 0 | 10^13 | 10^13 | 8 / 8 | 10^10 | 0 |
| `1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA` | rleaccel.cpp | 0 | 10^23 | 10^23 | 0 / 0 |  | 0 |
| `1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---` | regaccel.py |  | 10^111,528 | 10^28,210 | 31 / 1 | 10^13,998 | 0 |
| `1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---` | rleaccel.py | 0 | 10^30,862 | 10^30,862 | 48 / 6 | 10^21,230 | 0 |
| `1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE` | rleaccel_auto.py | 0 | 10^1,700 | 10^1,700 | 7 / 4 | 10^203 | 0 |
| `1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB` | regaccel.py |  | 10^7 | 10^7 | 59 / 59 | 10^7 | 0 |
| `1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB` | regaccel.py |  | 10^20,673 |  | 0 / 0 |  | 0 |
| `1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---` | regaccel.py |  | 10^139 | 10^91 | 2 / 2 | 10^10 | 0 |
| `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD` | regaccel.py |  | 10^196 | 10^161 | 2 / 2 | 10^9 | 0 |
| `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` | regaccel.py |  | 10^203,569 | 10^79,981 | 0 / 0 |  | 0 |
| `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` | rleaccel_rec.py | 0 | 10^79,981 | 10^79,981 | 26 / 5 | 10^39,350 | 0 |
| `1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---` | regaccel.py |  | 10^177 | 10^163 | 1 / 1 | 10^3 | 0 |
| `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` | rleaccel_rec.py | 0 | 10^934 | 10^934 | 6 / 6 | 10^7 | 0 |
| `1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---` | regaccel.py |  | 10^177,252 | 10^58,770 | 28 / 1 | 10^37,184 | 0 |
| `1RB0LE_0RC---_1RD0LA_1RE0RA_0LF1LD_1LC1RF` | rleaccel_auto.py | 0 | 10^12 | 10^12 | 36 / 35 | 10^10 | 0 |
| `1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---` | regaccel.py |  | 10^29 | 10^18 | 7 / 2 | 10^18 | 0 |
| `1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---` | rleaccel.cpp | 0 | 10^17 | 10^17 | 0 / 0 |  | 0 |
| `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` | rleaccel_rec.py | 0 | 10^251 | 10^251 | 66 / 6 | 10^251 | 0 |
| `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` | rleaccel_auto.py | 0 | 10^7,514 | 10^7,514 | 15 / 5 | 10^1,034 | 0 |
| `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA` | regaccel.py |  | 10^113,280 | 10^35,019 | 43 / 1 | 10^27,361 | 0 |
| `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA` | rleaccel.py | 0 | 10^38,782 | 10^38,782 | 66 / 6 | 10^38,782 | 0 |
| `1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---` | rleaccel.cpp | 0 | 10^23 | 10^23 | 0 / 0 |  | 0 |
| `1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD` | rleaccel_auto.py | 0 | 10^381 | 10^382 | 66 / 6 | 10^382 | 0 |
| `1RB0LE_1RC---_1RD1RE_1LA0RF_0RC0LA_0LC0RB` | rleaccel_auto.py | 0 | 10^12 | 10^12 | 66 / 15 | 10^12 | 0 |
| `1RB0LE_1RC0LB_1RD0RC_1LA1RC_---1LF_1LB1LD` | rleaccel.cpp | 0 | 10^16 | 10^16 | 2 / 0 | 10^14 | 0 |
| `1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---` | rleaccel_auto.py | 0 | 10^13 | 10^13 | 10 / 7 | 10^11 | 0 |
| `1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---` | regaccel.py |  | 10^4,173 | 10^1,418 | 58 / 0 | 10^1,418 | 0 |
| `1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---` | rleaccel.py | 0 | 10^5,835 | 10^5,835 | 16 / 6 | 10^1,925 | 0 |
| `1RB0LE_1RC1RE_0RD1RC_1LA0LB_1LF0RB_---1LD` | rleaccel.cpp | 0 | 10^17 | 10^16 | 13 / 0 | 10^16 | 0 |
| `1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---` | rleaccel.cpp | 0 | 10^11 | 10^11 | 60 / 0 | 10^11 | 0 |
| `1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---` | regaccel.py |  | 10^134 | 10^3 | 1 / 1 | 10^3 | 0 |
| `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` | rleaccel.cpp | 0 | 10^12 | 10^12 | 0 / 0 |  | 0 |
| `1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD` | regaccel.py |  | 10^7 | 10^7 | 8 / 8 | 10^7 | 0 |
| `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` | regaccel.py |  | 10^21 | 10^18 | 2 / 1 | 10^18 | 0 |
| `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` | rleaccel.cpp | 0 | 10^16 | 10^16 | 60 / 0 | 10^16 | 0 |
| `1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB` | rleaccel_auto.py | 0 | 10^14 | 10^14 | 66 / 6 | 10^14 | 0 |
| `1RB0LF_1LC0LA_---1RD_1RF1RE_1LF1RD_1LB0RE` | rleaccel_auto.py | 0 | 10^10 | 10^10 | 54 / 66 | 10^9 | 0 |
| `1RB0LF_1LC0LA_1RA0RD_---1RE_1LA1RC_0LB0RC` | rleaccel_auto.py | 0 | 10^27 | 10^27 | 66 / 7 | 10^27 | 0 |
| `1RB0LF_1LC0LD_1RD1LB_---1RE_0RA1RE_1LA0LE` | rleaccel_rec.py | 0 | 10^1,788 | 10^1,788 | 10 / 6 | 10^461 | 0 |
| `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` | regaccel.py |  | 10^90,539 | 10^12,834 | 61 / 1 | 10^12,834 | 0 |
| `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` | rleaccel_auto.py | 0 | 10^12,116 | 10^12,116 | 66 / 6 | 10^12,116 | 0 |
| `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA` | regaccel.py |  | 10^153 | 10^133 | 1 / 1 | 10^4 | 0 |
| `1RB0LF_1LC0RD_1LA1LC_---0RE_0RB1RA_1LC1LF` | rleaccel.cpp | 0 | 10^12 | 10^12 | 0 / 5 | 10^10 | 0 |
| `1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD` | rleaccel.cpp | 0 | 10^61 | 10^61 | 19 / 0 | 10^37 | 0 |
| `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA` | regaccel.py |  | 10^3,287 | 10^1,063 | 5 / 2 | 10^155 | 0 |
| `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA` | rleaccel.py | 0 | 10^1,615 | 10^1,615 | 7 / 6 | 10^225 | 0 |
| `1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LB---` | rleaccel_auto.py | 0 | 10^17 | 10^17 | 39 / 6 | 10^17 | 0 |
| `1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---` | rleaccel.cpp | 0 | 10^17 | 10^17 | 0 / 0 |  | 0 |
| `1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA` | rleaccel.cpp | 0 | 10^22 | 10^22 | 0 / 0 |  | 0 |
| `1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA` | regaccel.py |  | 10^35 | 10^31 | 1 / 1 | 10^3 | 0 |
| `1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---` | rleaccel_reprobe.py | 0 | 10^14 | 10^14 | 66 / 35 | 10^14 | 0 |
| `1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_---1RA` | rleaccel_auto.py | 0 | 10^11 | 10^11 | 8 / 43 | 10^8 | 0 |
| `1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---` | regaccel.py |  | 10^134 | 10^2 | 1 / 1 | 10^2 | 0 |
| `1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---` | rleaccel.cpp | 0 | 10^16 | 10^16 | 0 / 0 |  | 0 |
| `1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_---1RA` | rleaccel_auto.py | 0 | 10^11 | 10^11 | 7 / 41 | 10^8 | 0 |
| `1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---` | rleaccel_auto.py | 0 | 10^11 | 10^11 | 19 / 23 | 10^10 | 0 |
| `1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---` | rleaccel_auto.py | 0 | 10^5,233 | 10^5,233 | 66 / 6 | 10^5,233 | 0 |
| `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` | rleaccel.cpp | 0 | 10^16 | 10^16 | 61 / 0 | 10^16 | 0 |
| `1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA` | regaccel.py |  | 10^14 | 10^12 | 5 / 6 | 10^10 | 0 |
| `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB` | regaccel.py |  | 10^13 | 10^12 | 2 / 2 | 10^5 | 0 |
| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | rleaccel.cpp | 0 | 10^13 | 10^13 | 0 / 1 | 10^10 | 0 |
| `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` | rleaccel_auto.py | 0 | 10^9,603 | 10^9,603 | 66 / 6 | 10^9,603 | 0 |
| `1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE` | rleaccel.cpp | 0 | 10^38 | 10^38 | 0 / 0 |  | 0 |
| `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA` | rleaccel_auto.py | 0 | 10^12 | 10^12 | 16 / 19 | 10^10 | 0 |
| `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC` | rleaccel_auto.py | 0 | 10^23,003 | 10^23,003 | 66 / 5 | 10^23,003 | 0 |
| `1RB0RC_0LC0LE_1RA0RD_1LB1RF_1LC1LB_0RA---` | rleaccel_auto.py | 0 | 10^18 | 10^18 | 6 / 6 | 10^6 | 0 |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---` | regaccel.py |  | 10^217 | 10^215 | 1 / 1 | 10^3 | 0 |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---` | rleaccel.cpp | 0 | 10^16 | 10^16 | 0 / 0 |  | 0 |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---` | regaccel.py |  | 10^248 | 10^239 | 1 / 1 | 10^3 | 0 |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---` | rleaccel.cpp | 0 | 10^16 | 10^16 | 0 / 0 |  | 0 |
| `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD` | rleaccel.cpp | 0 | 10^23 | 10^23 | 0 / 0 |  | 0 |
| `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA` | regaccel.py |  | 10^26,604 | 10^2,978 | 61 / 2 | 10^2,978 | 0 |
| `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA` | rleaccel_rec.py | 0 | 10^21,315 | 10^21,315 | 36 / 6 | 10^10,562 | 0 |
| `1RB0RC_1RC---_1LD1RE_1LE0LD_1RA0LF_0RC0RB` | rleaccel_auto.py | 0 | 10^10,050 | 10^10,050 | 5 / 6 | 10^4 | 0 |
| `1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF` | regaccel.py |  | 10^139 | 10^90 | 1 / 1 | 10^3 | 0 |
| `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA` | rleaccel_auto.py | 0 | 10^70,398 | 10^70,398 | 66 / 4 | 10^70,398 | 0 |
| `1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RC---` | rleaccel.cpp | 0 | 10^28 | 10^28 | 0 / 0 |  | 0 |
| `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC` | regaccel.py |  | 10^15 | 10^13 | 5 / 5 | 10^10 | 0 |
| `1RB0RD_1RC0LF_0LA0RB_1RE---_1LB1RA_0LE0LF` | rleaccel_auto.py | 0 | 10^9 | 10^9 | 66 / 66 | 10^9 | 0 |
| `1RB0RD_1RC0LF_1LA0LB_---1RE_1LB1RA_0LC0RA` | rleaccel_auto.py | 0 | 10^25 | 10^25 | 66 / 36 | 10^25 | 0 |
| `1RB0RD_1RC0RA_0LA0LE_1LC1RF_1LA1LC_0RB---` | rleaccel_auto.py | 0 | 10^18 | 10^18 | 66 / 6 | 10^18 | 0 |
| `1RB0RD_1RC1RB_1LD0LA_1LE0RA_0LF---_0LA0LC` | rleaccel_auto.py | 0 | 10^13 | 10^13 | 66 / 8 | 10^13 | 0 |
| `1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---` | regaccel.py |  | 10^139,210 | 10^20,822 | 4 / 1 | 10^6,937 | 0 |
| `1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---` | rleaccel_rec.py | 0 | 10^78,595 | 10^78,595 | 27 / 5 | 10^28,267 | 0 |
| `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` | regaccel.py |  | 10^128 | 10^114 | 2 / 2 | 10^8 | 0 |
| `1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC` | regaccel.py |  | 10^21,040 |  | 0 / 0 |  | 0 |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---` | regaccel.py |  | 10^324,379 | 10^114,220 | 46 / 0 | 10^98,419 | 0 |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---` | rleaccel_rec.py | 0 | 10^102,641 | 10^160,680 | 57 / 4 | 10^136,362 | 0 |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` | rleaccel_auto.py | 0 | 10^13 | 10^13 | 9 / 9 | 10^10 | 0 |
| `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` | regaccel.py |  | 10^299,809 | 10^104,468 | 59 / 0 | 10^101,410 | 0 |
| `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` | rleaccel_rec.py | 0 | 10^89,217 | 10^99,892 | 66 / 4 | 10^99,892 | 0 |
| `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` | regaccel.py |  | 10^15 | 10^12 | 2 / 2 | 10^10 | 0 |
| `1RB0RE_1LC0RA_1RF0RD_---1LE_0LB1LE_1LE1RC` | rleaccel_rec.py | 0 | 10^1,437 | 10^1,438 | 7 / 6 | 10^154 | 0 |
| `1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---` | regaccel.py |  | 10^39 | 10^3 | 1 / 1 | 10^3 | 0 |
| `1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---` | regaccel.py |  | 10^176 | 10^164 | 1 / 1 | 10^3 | 0 |
| `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` | regaccel.py |  | 10^162,204 | 10^44 | 1 / 0 | 10^44 | 0 |
| `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` | rleaccel_rec.py | 0 | 10^93,198 | 10^93,198 | 66 / 4 | 10^93,198 | 0 |
| `1RB0RE_1LC1LF_1RA0LD_1LB1LA_1RB1RC_---0LA` | rleaccel_auto.py | 0 | 10^80 | 10^80 | 15 / 6 | 10^32 | 0 |
| `1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA` | regaccel.py |  | 10^333 | 10^313 | 1 / 1 | 10^2 | 0 |
| `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---` | regaccel.py |  | 10^97,153 | 10^6,537 | 3 / 1 | 10^647 | 0 |
| `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---` | rleaccel.py | 0 | 10^25,107 | 10^25,107 | 12 / 6 | 10^2,478 | 0 |
| `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF` | regaccel.py |  | 10^208,047 | 10^71,885 | 13 / 1 | 10^28,782 | 0 |
| `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF` | rleaccel_rec.py | 0 | 10^87,702 | 10^87,702 | 37 / 4 | 10^45,401 | 0 |
| `1RB0RE_1RC0LE_0RD---_0RE0RA_1LF0LB_1LA1LF` | rleaccel_auto.py | 0 | 10^13 | 10^13 | 66 / 9 | 10^13 | 0 |
| `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD` | regaccel.py |  | 10^110,012 |  | 0 / 0 |  | 0 |
| `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD` | rleaccel.py | 0 | 10^30,400 | 10^30,400 | 15 / 6 | 10^4,464 | 0 |
| `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | rleaccel_auto.py | 0 | 10^17,950 | 10^17,950 | 38 / 5 | 10^9,585 | 0 |
| `1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA` | regaccel.py |  | 10^208,019 | 10^71,515 | 13 / 1 | 10^28,792 | 0 |
| `1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA` | rleaccel.py | 0 | 10^48,017 | 10^48,017 | 63 / 5 | 10^45,620 | 0 |
| `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA` | regaccel.py |  | 10^205,469 | 10^70,574 | 13 / 1 | 10^28,063 | 0 |
| `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA` | rleaccel_auto.py | 0 | 10^77,198 | 10^77,198 | 41 / 4 | 10^45,073 | 0 |
| `1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---` | regaccel.py |  | 10^22 | 10^16 | 9 / 2 | 10^16 | 0 |
| `1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD` | rleaccel.cpp | 0 | 10^40 | 10^40 | 0 / 0 |  | 0 |
| `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` | regaccel.py |  | 10^195 | 10^156 | 2 / 2 | 10^7 | 0 |
| `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB` | regaccel.py |  | 10^86,030 | 10^30,033 | 24 / 1 | 10^16,372 | 0 |
| `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB` | rleaccel.py | 0 | 10^25,722 | 10^25,722 | 66 / 5 | 10^25,722 | 0 |
| `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` | regaccel.py |  | 10^84,951 | 10^28,478 | 24 / 1 | 10^15,217 | 0 |
| `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` | rleaccel.py | 0 | 10^25,927 | 10^25,927 | 66 / 5 | 10^25,927 | 0 |
| `1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---` | regaccel.py |  | 10^283 | 10^260 | 1 / 1 | 10^2 | 0 |
| `1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC` | rleaccel_auto.py | 0 | 10^16 | 10^16 | 30 / 6 | 10^15 | 0 |
| `1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD` | rleaccel.cpp | 0 | 10^23 | 10^23 | 0 / 0 |  | 0 |
| `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` | regaccel.py |  | 10^130,329 | 10^3 | 1 / 1 | 10^3 | 0 |
| `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` | rleaccel_auto.py | 0 | 10^186,632 | 10^186,632 | 35 / 5 | 10^90,208 | 0 |
| `1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---` | rleaccel_auto.py | 0 | 10^12 | 10^12 | 26 / 11 | 10^12 | 0 |
| `1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF` | rleaccel.cpp | 0 | 10^22 | 10^22 | 0 / 0 |  | 0 |
| `1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---` | regaccel.py |  | 10^15 | 10^3 | 1 / 1 | 10^3 | 0 |
| `1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---` | regaccel.py |  | 10^112,352 | 10^34,214 | 22 / 1 | 10^15,058 | 0 |
| `1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC` | rleaccel.cpp | 0 | 10^22 | 10^22 | 57 / 0 | 10^22 | 0 |
| `1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD` | regaccel.py |  | 10^193,089 |  | 0 / 0 |  | 0 |
| `1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD` | rleaccel_rec.py | 0 | 10^78,053 | 10^78,053 | 9 / 5 | 10^3,884 | 0 |
| `1RB1LB_1RC0RD_0LA1RE_0RF1LC_1LA0RB_---1LC` | rleaccel.cpp | 0 | 10^16 | 10^16 | 0 / 0 |  | 0 |
| `1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---` | regaccel.py |  | 10^202,939 | 10^68,553 | 8 / 0 | 10^16,438 | 0 |
| `1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---` | rleaccel_auto.py | 0 | 10^39,215 | 10^39,215 | 55 / 5 | 10^32,028 | 0 |
| `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC` | regaccel.py |  | 10^130 | 10^114 | 2 / 2 | 10^7 | 0 |
| `1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD` | rleaccel.cpp | 0 | 10^14 | 10^14 | 61 / 0 | 10^14 | 0 |
| `1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---` | regaccel.py |  | 10^176,050 | 10^59,414 | 18 / 1 | 10^26,207 | 0 |
| `1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---` | rleaccel.py | 0 | 10^41,345 | 10^41,346 | 66 / 5 | 10^41,346 | 0 |
| `1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---` | regaccel.py |  | 10^113,165 | 10^33,107 | 20 / 1 | 10^12,255 | 0 |
| `1RB1LC_1LA1RF_0RD1RD_0RA0LE_1LA0LE_0RC---` | rleaccel_auto.py | 0 | 10^137 | 10^137 | 7 / 7 | 10^10 | 0 |
| `1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB` | rleaccel_auto.py | 0 | 10^6,130 | 10^6,130 | 66 / 6 | 10^6,130 | 0 |
| `1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA` | regaccel.py |  | 10^175,810 | 10^59,743 | 17 / 1 | 10^25,019 | 0 |
| `1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA` | rleaccel.py | 0 | 10^48,365 | 10^48,365 | 61 / 5 | 10^44,379 | 0 |
| `1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC` | rleaccel.cpp | 0 | 10^22 | 10^22 | 0 / 0 |  | 0 |
| `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE` | regaccel.py |  | 10^3,084 | 10^1,037 | 3 / 1 | 10^141 | 0 |
| `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE` | rleaccel.py | 0 | 10^1,516 | 10^1,516 | 7 / 6 | 10^193 | 0 |
| `1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA` | regaccel.py |  | 10^186,095 | 10^6 | 1 / 1 | 10^6 | 0 |
| `1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA` | rleaccel_auto.py | 0 | 10^41,883 | 10^41,883 | 23 / 6 | 10^10,477 | 0 |
| `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF` | rleaccel_auto.py | 0 | 10^16 | 10^16 | 46 / 6 | 10^15 | 0 |
| `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA` | regaccel.py |  | 10^17 | 10^15 | 64 / 4 | 10^15 | 0 |
| `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA` | rleaccel_auto.py | 0 | 10^22,057 | 10^22,057 | 36 / 5 | 10^10,559 | 0 |
| `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---` | regaccel.py |  | 10^190 | 10^166 | 2 / 2 | 10^10 | 0 |
| `1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_---0LB` | rleaccel_auto.py | 0 | 10^10 | 10^10 | 58 / 66 | 10^9 | 0 |
| `1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB` | rleaccel.cpp | 0 | 10^16 | 10^16 | 0 / 0 |  | 0 |
| `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD` | regaccel.py |  | 10^2,708 | 10^904 | 6 / 1 | 10^214 | 0 |
| `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD` | rleaccel.py | 0 | 10^1,709 | 10^1,709 | 8 / 6 | 10^311 | 0 |
| `1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC` | regaccel.py |  | 10^101,395 | 10^20,470 | 64 / 1 | 10^20,470 | 0 |
| `1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC` | rleaccel_rec.py | 0 | 10^55,025 | 10^55,025 | 66 / 5 | 10^55,025 | 0 |
| `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB` | regaccel.py |  | 10^5,137 | 10^1,612 | 1 / 1 | 10^5 | 0 |
| `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD` | regaccel.py |  | 10^26,352 | 10^4,433 | 1 / 1 | 10^5 | 0 |
| `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD` | rleaccel.cpp | 0 | 10^17 | 10^17 | 0 / 0 |  | 0 |
| `1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC` | regaccel.py |  | 10^26,352 | 10^4,638 | 1 / 1 | 10^5 | 0 |
| `1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC` | rleaccel.cpp | 0 | 10^17 | 10^17 | 0 / 0 |  | 0 |
| `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE` | regaccel.py |  | 10^213,008 | 10^2,275 | 1 / 0 | 10^2,275 | 0 |
| `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE` | rleaccel_rec.py | 0 | 10^90,396 | 10^90,397 | 62 / 4 | 10^84,186 | 0 |
| `1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF` | regaccel.py |  | 10^128 | 10^93 | 1 / 1 | 10^3 | 0 |
| `1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD` | rleaccel.cpp | 0 | 10^9 | 10^9 | 0 / 60 | 10^9 | 0 |
| `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` | rleaccel.cpp | 0 | 10^41 | 10^39 | 0 / 0 |  | 0 |
| `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD` | regaccel.py |  | 10^703 | 10^558 | 5 / 1 | 10^558 | 0 |
| `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD` | rleaccel_auto.py | 0 | 10^18,467 | 10^18,468 | 66 / 6 | 10^18,468 | 0 |
| `1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC` | rleaccel_rec.py | 0 | 10^88 | 10^88 | 10 / 6 | 10^36 | 0 |
| `1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---` | regaccel.py |  | 10^203,023 | 10^70,100 | 20 / 0 | 10^36,695 | 0 |
| `1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---` | rleaccel_auto.py | 0 | 10^38,669 | 10^38,669 | 66 / 5 | 10^38,669 | 0 |
| `1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_---0RA` | regaccel.py |  | 10^145 | 10^123 | 1 / 1 | 10^5 | 0 |
| `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` | regaccel.py |  | 10^262 | 10^224 | 1 / 1 | 10^2 | 0 |
| `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE` | rleaccel.cpp | 0 | 10^23 | 10^23 | 0 / 0 |  | 0 |
| `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD` | regaccel.py |  | 10^246 | 10^215 | 1 / 1 | 10^2 | 0 |
| `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` | regaccel.py |  | 10^96,987 | 10^29,165 | 50 / 2 | 10^24,941 | 0 |
| `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` | rleaccel_auto.py | 0 | 10^6,365 | 10^6,365 | 66 / 6 | 10^6,365 | 0 |
| `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` | regaccel.py |  | 10^175,236 | 10^57,611 | 20 / 1 | 10^29,356 | 0 |
| `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` | rleaccel_rec.py | 0 | 10^46,615 | 10^47,571 | 65 / 6 | 10^46,779 | 0 |
| `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE` | regaccel.py |  | 10^27,877 | 10^2,856 | 63 / 2 | 10^2,856 | 0 |
| `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE` | rleaccel_rec.py | 0 | 10^21,747 | 10^21,747 | 23 / 6 | 10^6,030 | 0 |
| `1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---` | regaccel.py |  | 10^241 | 10^225 | 1 / 1 | 10^3 | 0 |
| `1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA` | regaccel.py |  | 10^10 | 10^4 | 1 / 1 | 10^4 | 0 |
| `1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA` | regaccel.py |  | 10^61 | 10^4 | 1 / 1 | 10^4 | 0 |
| `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC` | regaccel.py |  | 10^203,321 | 10^68,805 | 8 / 0 | 10^16,508 | 0 |
| `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC` | rleaccel_rec.py | 0 | 10^43,391 | 10^45,272 | 48 / 6 | 10^31,678 | 0 |
| `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD` | regaccel.py |  | 10^129 | 10^116 | 2 / 2 | 10^8 | 0 |
| `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` | rleaccel.cpp | 0 | 10^23 | 10^23 | 0 / 0 |  | 0 |
| `1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_---0LD` | rleaccel_auto.py | 0 | 10^2,911 | 10^2,911 | 45 / 6 | 10^1,780 | 0 |
| `1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC` | rleaccel.cpp | 0 | 10^22 | 10^22 | 0 / 0 |  | 0 |
| `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | regaccel.py |  | 10^203,416 | 10^66,494 | 13 / 1 | 10^26,040 | 0 |
| `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | rleaccel_rec.py | 0 | 10^82,866 | 10^82,866 | 39 / 4 | 10^45,512 | 0 |
| `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC` | regaccel.py |  | 10^18 |  | 0 / 0 |  | 0 |
| `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC` | rleaccel_rec.py | 0 | 10^95,322 | 10^95,322 | 45 / 4 | 10^61,700 | 0 |
| `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA` | regaccel.py |  | 10^163,946 | 10^3 | 1 / 1 | 10^3 | 0 |
| `1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB` | rleaccel_auto.py | 0 | 10^16 | 10^16 | 66 / 6 | 10^16 | 0 |
| `1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---` | rleaccel_auto.py | 0 | 10^14 | 10^14 | 66 / 7 | 10^14 | 0 |
| `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB` | regaccel.py |  | 10^12 | 10^5 | 2 / 2 | 10^5 | 0 |
| `1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC` | rleaccel.cpp | 0 | 10^14 | 10^14 | 0 / 0 |  | 0 |
| `1RB1RA_1RC1LB_0LD0RA_1RF1LE_---1LF_1LC0LF` | rleaccel_auto.py | 0 | 10^10 | 10^10 | 7 / 57 | 10^7 | 0 |
| `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` | regaccel.py |  | 10^100,539 | 10^31,505 | 33 / 1 | 10^19,915 | 0 |
| `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` | rleaccel_auto.py | 0 | 10^9,068 | 10^9,068 | 66 / 6 | 10^9,068 | 0 |
| `1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RF---_0RA0RF` | rleaccel.cpp | 0 | 10^16 | 10^16 | 0 / 0 |  | 0 |
| `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | regaccel.py |  | 10^100,309 | 10^32,314 | 56 / 1 | 10^29,956 | 0 |
| `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | rleaccel_auto.py | 0 | 10^15,485 | 10^15,485 | 66 / 5 | 10^15,485 | 0 |
| `1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA` | regaccel.py |  | 10^179,118 | 10^60,396 | 3 / 1 | 10^531 | 0 |
| `1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA` | rleaccel_rec.py | 0 | 10^89,359 | 10^89,359 | 8 / 4 | 10^2,736 | 0 |
| `1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---` | regaccel.py |  | 10^177 | 10^161 | 1 / 1 | 10^3 | 0 |
| `1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE` | rleaccel.cpp | 0 | 10^23 | 10^23 | 0 / 0 |  | 0 |
| `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` | rleaccel.cpp | 0 | 10^23 | 10^23 | 0 / 0 |  | 0 |
| `1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE` | rleaccel.cpp | 0 | 10^23 | 10^23 | 0 / 0 |  | 0 |
| `1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE` | rleaccel.cpp | 0 | 10^22 | 10^22 | 0 / 0 |  | 0 |
| `1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB` | regaccel.py |  | 10^15 | 10^13 | 4 / 5 | 10^8 | 0 |
| `1RB1RD_1LC0LE_1LD0LB_0RB0RA_1RD1LF_0LC---` | rleaccel_auto.py | 0 | 10^17 | 10^17 | 66 / 6 | 10^17 | 0 |
| `1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---` | regaccel.py |  | 10^299,820 | 10^105,933 | 21 / 0 | 10^61,009 | 0 |
| `1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---` | rleaccel_rec.py | 0 | 10^91,400 | 10^103,423 | 58 / 5 | 10^89,598 | 0 |
| `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` | rleaccel_auto.py | 0 | 10^17 | 10^17 | 27 / 6 | 10^16 | 0 |
| `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD` | regaccel.py |  | 10^7 | 10^6 | 9 / 9 | 10^6 | 0 |
| `1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB` | rleaccel_auto.py | 0 | 10^12 | 10^12 | 11 / 18 | 10^9 | 0 |
| `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB` | rleaccel_auto.py | 0 | 10^1,866 | 10^1,866 | 66 / 40 | 10^1,866 | 0 |
| `1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE` | rleaccel_auto.py | 0 | 10^12 | 10^12 | 9 / 13 | 10^9 | 0 |
| `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB` | rleaccel.cpp | 0 | 10^38 | 10^38 | 0 / 0 |  | 0 |
| `1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---` | regaccel.py |  | 10^177 | 10^165 | 1 / 1 | 10^3 | 0 |
| `1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---` | regaccel.py |  | 10^324,703 | 10^113,962 | 8 / 0 | 10^30,717 | 0 |
| `1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---` | rleaccel_rec.py | 0 | 10^103,694 | 10^160,604 | 26 / 4 | 10^52,296 | 0 |
| `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` | regaccel.py |  | 10^42 | 10^17 | 2 / 1 | 10^17 | 0 |
| `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` | rleaccel_auto.py | 0 | 10^20,372 | 10^20,372 | 66 / 5 | 10^20,372 | 0 |
| `1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE` | regaccel.py |  | 10^3,085 | 10^1,026 | 5 / 1 | 10^232 | 0 |
| `1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE` | rleaccel.py | 0 | 10^1,492 | 10^1,492 | 9 / 6 | 10^340 | 0 |
| `1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD` | regaccel.py |  | 10^27,640 | 10^5,302 | 1 / 1 | 10^4 | 0 |
| `1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD` | rleaccel.cpp | 0 | 10^16 | 10^16 | 0 / 0 |  | 0 |
| `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` | regaccel.py |  | 10^319 | 10^299 | 1 / 1 | 10^3 | 0 |
| `1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC` | rleaccel_auto.py | 0 | 10^11 | 10^11 | 17 / 22 | 10^10 | 0 |
| `1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA` | rleaccel_auto.py | 0 | 10^32,820 | 10^32,820 | 7 / 5 | 10^379 | 0 |
| `1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF` | regaccel.py |  | 10^212,345 |  | 0 / 0 |  | 0 |
| `1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF` | rleaccel_rec.py | 0 | 10^83,970 | 10^83,970 | 46 / 4 | 10^55,796 | 0 |
| `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | rleaccel_auto.py | 0 | 10^13,189 | 10^13,189 | 8 / 6 | 10^405 | 0 |
| `1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC` | rleaccel.cpp | 0 | 10^10 | 10^10 | 0 / 46 | 10^10 | 0 |
| `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE` | rleaccel.cpp | 0 | 10^23 | 10^23 | 0 / 0 |  | 0 |
| `1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB` | rleaccel_auto.py | 0 | 10^1,050 | 10^1,050 | 8 / 5 | 10^183 | 0 |
| `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE` | rleaccel_reprobe.py | 0 | 10^1,047 | 10^1,047 | 45 / 6 | 10^441 | 0 |
| `1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA` | rleaccel_auto.py | 0 | 10^13 | 10^13 | 9 / 9 | 10^10 | 0 |
| `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---` | regaccel.py |  | 10^124 | 10^93 | 2 / 2 | 10^9 | 0 |
| `1RB1RF_1LC0RF_1LE0LD_1RC0LB_---1RA_1LB1RA` | rleaccel_auto.py | 0 | 10^10 | 10^10 | 60 / 66 | 10^9 | 0 |
| `1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC` | rleaccel_auto.py | 0 | 10^6,156 | 10^6,156 | 66 / 43 | 10^6,156 | 0 |
| `1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD` | rleaccel_rec.py | 0 | 10^909 | 10^910 | 6 / 6 | 10^7 | 0 |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | rleaccel.cpp | 0 | 10^23 | 10^23 | 0 / 0 |  | 0 |
| `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` | regaccel.py |  | 10^110,443 |  | 0 / 0 |  | 0 |
| `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` | rleaccel.py | 0 | 10^29,100 | 10^29,100 | 14 / 6 | 10^3,792 | 0 |
| `1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB` | regaccel.py |  | 10^27,451 | 10^5,302 | 1 / 1 | 10^4 | 0 |
| `1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB` | rleaccel.cpp | 0 | 10^16 | 10^16 | 0 / 0 |  | 0 |
| `1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---` | regaccel.py |  | 10^112,456 | 10^34,530 | 21 / 1 | 10^14,761 | 0 |
| `1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---` | rleaccel.py | 0 | 10^35,914 | 10^35,914 | 49 / 6 | 10^25,699 | 0 |
| `1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---` | rleaccel_auto.py | 0 | 10^10 | 10^10 | 20 / 45 | 10^8 | 0 |
