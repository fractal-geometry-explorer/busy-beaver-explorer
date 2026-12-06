"""Maps not in tools/hpre: parsed DeepMind-style Lean maps (lean2isl.py) and hand transcriptions of Lean `next`/`mapc`."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lean2isl import model
HOLD = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'holdouts')
NEW = []
for m in ['1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---', '1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB',
          '1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC']:
    NEW.append(model(f'{HOLD}/{m}/lean/DMMap.lean', m))

# 1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE  lean/DMMap.lean next (H89542); Run(a) is a non-halting sink.
def f89542(s):
    t, v = s
    if t == 'Run': return ('Run', (v[0] + 1,))
    a, c, d = v
    if a >= 2: return ('A', (a - 2, c + 1, d))
    if a == 0:
        if d == 0: return None
        if d == 1: return ('A', (2*c + 1, 0, 0))
        return ('A', (2*c + 1, 1, d - 2))
    if d == 0: return ('Run', (1,)) if c % 2 == 0 else ('A', (2, 0, 3*c + 4))
    if d == 1: return ('A', (2, 0, 3*c + 6)) if c % 2 == 0 else ('A', (3*c + 5, 0, 0))
    return ('A', (3*c + 7, 0, d - 2)) if c % 2 == 0 else ('A', (3*c + 5, 0, d - 1))
NEW.append(dict(name='1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE', lean='lean/DMMap.lean next (hand)', py=f89542,
 rel='''{ Run[a] -> Run[a+1]; A[a,c,d] -> A[a-2,c+1,d] : a >= 2;
   A[0,c,1] -> A[2c+1,0,0]; A[0,c,d] -> A[2c+1,1,d-2] : d >= 2;
   A[1,c,0] -> Run[1] : c mod 2 = 0; A[1,c,0] -> A[2,0,3c+4] : c mod 2 = 1;
   A[1,c,1] -> A[2,0,3c+6] : c mod 2 = 0; A[1,c,1] -> A[3c+5,0,0] : c mod 2 = 1;
   A[1,c,d] -> A[3c+7,0,d-2] : d >= 2 and c mod 2 = 0; A[1,c,d] -> A[3c+5,0,d-1] : d >= 2 and c mod 2 = 1 }''',
 halt='{ A[0,c,0] }', universe='{ A[a,c,d] : a >= 0 and c >= 0 and d >= 0; Run[a] : a >= 0 }',
 start='{ A[2,0,1] }', start_py=('A', (2, 0, 1))))

# 1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC  lean/DMMap.lean next
def f_ab(s):
    t, v = s
    if t == 'A':
        a, b = v
        if a < b: return ('A', (2*a + 2, b - a - 1))
        if a == b: return None
        if (a - b - 1) % 2 == 0: return ('A', (2*((a - b - 1)//2) + 2, 2*b + 2))
        return ('B', (2, 2*((a - b - 1)//2) + 1, b + 1))
    a, b, c = v
    if a < b: return ('B', (2*a + 2, b - a - 1, c))
    if a == b: return ('A', (2, 4*a + 2*c + 6))
    return ('A', (2, 2*a + 2*c + 2))
NEW.append(dict(name='1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC', lean='lean/DMMap.lean next (hand)', py=f_ab,
 rel='''{ A[a,b] -> A[2a+2, b-a-1] : a < b; A[a,b] -> A[a-b+1, 2b+2] : a > b and (a - b - 1) mod 2 = 0;
   A[a,b] -> B[2, a-b-1, b+1] : a > b and (a - b - 1) mod 2 = 1;
   B[a,b,c] -> B[2a+2, b-a-1, c] : a < b; B[a,b,c] -> A[2, 4a+2c+6] : a = b; B[a,b,c] -> A[2, 2a+2c+2] : a > b }''',
 halt="{ A[a,b] : a = b }", universe='{ A[a,b] : a >= 0 and b >= 0; B[a,b,c] : a >= 0 and b >= 0 and c >= 0 }',
 start='{ A[2,0] }', start_py=('A', (2, 0))))

# 1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA  lean/Map.lean mapc (start (74, 30): Map.lean orbit)
def f_mapc(s):
    a, c = s[1]
    if a % 2 == 1 or a < 4 or c < 6: return 'undef'
    if c % 2 == 0:
        if c <= a + 8: return ('S', (a + 12 - c, 3*c - 6))
        if c <= a + 12: return None
        return ('S', (c - a - 10, 3*a + 27))
    if c + 5 <= a: return ('S', (a - c - 1, 3*c + 6))
    if c < a: return None
    return ('S', (c - a + 3, 3*a))
NEW.append(dict(name='1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA', lean='lean/Map.lean mapc (hand)', py=f_mapc,
 rel='''{ S[a,c] -> S[a+12-c, 3c-6] : a mod 2 = 0 and a >= 4 and c >= 6 and c mod 2 = 0 and c <= a + 8;
   S[a,c] -> S[c-a-10, 3a+27] : a mod 2 = 0 and a >= 4 and c >= 6 and c mod 2 = 0 and c > a + 12;
   S[a,c] -> S[a-c-1, 3c+6] : a mod 2 = 0 and a >= 4 and c >= 6 and c mod 2 = 1 and c + 5 <= a;
   S[a,c] -> S[c-a+3, 3a] : a mod 2 = 0 and a >= 4 and c >= 6 and c mod 2 = 1 and c >= a }''',
 halt='{ S[a,c] : a mod 2 = 0 and a >= 4 and c >= 6 and ((c mod 2 = 0 and a + 8 < c <= a + 12) or (c mod 2 = 1 and a - 5 < c < a)) }',
 universe='{ S[a,c] : a mod 2 = 0 and a >= 4 and c >= 6 }', start='{ S[74,30] }', start_py=('S', (74, 30))))
