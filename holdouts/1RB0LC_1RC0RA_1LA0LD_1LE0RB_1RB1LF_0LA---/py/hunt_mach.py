import engine
MACH = {
 '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---': ('1RB', 'A'),
 '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---': ('1LC', 'A'),
 '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---': ('1RD', 'A'),
 '1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---': ('1RB', 'B'),
 '1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---': ('1LC', 'B'),
 '1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---': ('1RD', 'B'),
}
def setup(m):
    e0, st = MACH[m]
    engine.T[('E', 0)] = (1, 1 if e0[1] == 'R' else -1, e0[2])
    return st
