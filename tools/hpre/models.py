"""Lean-proved macro maps of BB(6) holdouts (holdouts/<M>/lean/*), transcribed twice: `py` mirrors the Lean `next`
(None = the Lean map says halt), `rel` is the same map as an isl relation. validate.py checks they agree.
Mode tags: isl tuple names. 'halt' = states whose next macro step halts."""
MODELS = []
def add(**kw): MODELS.append(kw)

def f166535(s):
    m, n = s[1]
    if n < 3: return 'undef'
    k, r = (n-3)//3, (n-3) % 3
    if r == 0: return ('S', (2*k+4, 5)) if m == 0 else ('S', (m-1, 8*k+19))
    if r == 1:
        if m == 0: return ('S', (0, 8*k+18))
        if m == 1: return None
        return ('S', (m-2, 8*k+29))
    if m == 0: return ('S', (0, 8*k+18))
    if m == 1: return ('S', (2*k+8, 5))
    return ('S', (m-2, 8*k+35))
add(name='1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA', lean='Map.lean next', py=f166535,
 rel='''{ S[m,n] -> S[a,b] : exists k : k >= 0 and (
   (n = 3k+3 and m = 0 and a = 2k+4 and b = 5) or (n = 3k+3 and m >= 1 and a = m-1 and b = 8k+19) or
   (n = 3k+4 and m = 0 and a = 0 and b = 8k+18) or (n = 3k+4 and m >= 2 and a = m-2 and b = 8k+29) or
   (n = 3k+5 and m = 0 and a = 0 and b = 8k+18) or (n = 3k+5 and m = 1 and a = 2k+8 and b = 5) or
   (n = 3k+5 and m >= 2 and a = m-2 and b = 8k+35)) }''',
 halt='{ S[m,n] : m = 1 and exists k : k >= 0 and n = 3k+4 }',
 universe='{ S[m,n] : m >= 0 and n >= 3 }', start='{ S[14,5] }')

def f86694(s):
    p, r = s[1]
    if p == 1: return ('S', (r+4, 1))
    if p == 2: return ('S', (r+5, 1)) if r % 3 == 1 else (('S', (r+3, 2)) if r % 3 == 2 else None)
    if p % 3 == 0: return ('S', (4*(p//3-1)+r+6, 1))
    if p % 3 == 1: return ('S', (4*((p-4)//3)+r+8, 1))
    return ('S', ((p-5)//3+1, 2*((p-5)//3)+r+5))
add(name='1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB', lean='Map.lean f', py=f86694,
 rel='''{ S[p,r] -> S[a,b] : r >= 1 and ( (p = 1 and a = r+4 and b = 1) or
   (p = 2 and (r - 1) mod 3 = 0 and a = r+5 and b = 1) or (p = 2 and (r - 2) mod 3 = 0 and a = r+3 and b = 2) or
   (exists q : q >= 1 and p = 3q and a = 4q+r+2 and b = 1) or
   (exists q : q >= 1 and p = 3q+1 and a = 4q+r+4 and b = 1) or
   (exists q : q >= 1 and p = 3q+2 and a = q and b = 2q+r+3)) }''',
 halt='{ S[p,r] : p = 2 and r >= 1 and r mod 3 = 0 }', universe='{ S[p,r] : p >= 1 and r >= 1 }', start='{ S[3,1] }')

def f_b0rb_lc(s):
    p, r = s[1]
    if p == 1: return None
    if p == 3: return ('S', (r+5, 2)) if r % 2 == 1 else ('S', (r+5, 1))
    if p % 2 == 0: return ('S', (3*((p-2)//2)+r+4, 1))
    return ('S', ((p-1)//2-1, (p-1)//2+r+3))
add(name='1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC', lean='Map.lean f', py=f_b0rb_lc,
 rel='''{ S[p,r] -> S[a,b] : r >= 1 and ( (p = 3 and r mod 2 = 1 and a = r+5 and b = 2) or
   (p = 3 and r mod 2 = 0 and a = r+5 and b = 1) or
   (exists q : q >= 1 and p = 2q and a = 3q+r+1 and b = 1) or
   (exists q : q >= 2 and p = 2q+1 and a = q-1 and b = q+r+3)) }''',
 halt='{ S[p,r] : p = 1 and r >= 1 }', universe='{ S[p,r] : p >= 1 and r >= 1 }', start='{ S[2,2] }')

def f_b0re(s):
    k, z = s[1]
    if k % 2 == 0: return ('S', (0, 3*(k//2)+2)) if z == 0 else ('S', (3*(k//2)+1, z-1))
    if z == 0: return None
    if z == 1: return ('S', (0, 3*(k//2)+5))
    return ('S', (3*(k//2)+4, z-2))
add(name='1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB', lean='Macro.lean next', py=f_b0re,
 rel='''{ S[k,z] -> S[a,b] : exists h : h >= 0 and (
   (k = 2h and z = 0 and a = 0 and b = 3h+2) or (k = 2h and z >= 1 and a = 3h+1 and b = z-1) or
   (k = 2h+1 and z = 1 and a = 0 and b = 3h+5) or (k = 2h+1 and z >= 2 and a = 3h+4 and b = z-2)) }''',
 halt='{ S[k,z] : k mod 2 = 1 and z = 0 }', universe='{ S[k,z] : k >= 0 and z >= 0 }', start='{ S[0,5] }')

def f_b1la_0lc(s):
    p, q = s[1]
    if p == 0: return ('S', (2, q-1))
    if p == 1: return None
    if p % 2 == 1: return ('S', ((p-3)//2, q+(p+5)//2))
    return ('S', (3*p//2+q, 1))
add(name='1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE', lean='Reduction.lean F (p = 1 is the halting fixed point)', py=f_b1la_0lc,
 rel='''{ S[p,q] -> S[a,b] : (p = 0 and q >= 1 and a = 2 and b = q-1) or
   (exists h : h >= 1 and p = 2h+1 and a = h-1 and b = q+h+3) or (exists h : h >= 1 and p = 2h and a = 3h+q and b = 1) }''',
 halt='{ S[p,q] : p = 1 }', universe='{ S[p,q] : p >= 0 and q >= 0 and (p > 0 or q >= 1) }', start='{ S[0,2] }')

def f_doucette(s):
    b, c = s[1]
    if b == 0: return ('S', (c+2, 1))
    if b == 1: return None
    B = b-2
    return ('S', (5*(B//2)+c+7, 1)) if B % 2 == 0 else ('S', (B//2, B//2+c+4))
add(name='1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD', lean='Macro.lean g', py=f_doucette,
 rel='''{ S[b,c] -> S[x,y] : (b = 0 and x = c+2 and y = 1) or
   (exists h : h >= 0 and b = 2h+2 and x = 5h+c+7 and y = 1) or (exists h : h >= 0 and b = 2h+3 and x = h and y = h+c+4) }''',
 halt='{ S[b,c] : b = 1 }', universe='{ S[b,c] : b >= 0 and c >= 0 }', start='{ S[3,1] }')

def f_round(s):
    m, k = s[1]
    if m % 3 == 0: return ('S', (4*(m//3)+4, max(k-1, 0)))
    if m % 3 == 1: return ('S', (4*(m//3)+4, k+1))
    if k == 0: return None
    return ('S', (4*(m//3)+5, k+1))
add(name='1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC', lean='Round.lean next', py=f_round,
 rel='''{ S[m,k] -> S[a,b] : exists q : q >= 0 and (
   (m = 3q and k >= 1 and a = 4q+4 and b = k-1) or (m = 3q and k = 0 and a = 4q+4 and b = 0) or
   (m = 3q+1 and a = 4q+4 and b = k+1) or (m = 3q+2 and k >= 1 and a = 4q+5 and b = k+1)) }''',
 halt='{ S[m,k] : m mod 3 = 2 and k = 0 }', universe='{ S[m,k] : m >= 0 and k >= 0 }', start='{ S[8,1] }')

def f_b1ra_0lc(s):
    p, a = s[1]
    if a % 2 == 1: return ('S', (p+2, 3*(a//2)+4))
    if p == 0: return None
    return ('S', (p-1, 3*(a//2)+2))
add(name='1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA', lean='Macro.lean nxt', py=f_b1ra_0lc,
 rel='''{ S[p,a] -> S[x,y] : exists h : h >= 0 and ((a = 2h+1 and x = p+2 and y = 3h+4) or (a = 2h and p >= 1 and x = p-1 and y = 3h+2)) }''',
 halt='{ S[p,a] : p = 0 and a mod 2 = 0 }', universe='{ S[p,a] : p >= 0 and a >= 0 }', start='{ S[2,7] }')

def f_euclid1(s):
    p, r = s[1]
    if r >= p+2: return ('S', (2*p+2, r-p-1))
    if r == p+1: return None
    if r == p: return ('S', (2, 4*p+1))
    return ('S', (p-r, 4*r+2))
add(name='1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE', lean='Map.lean f', py=f_euclid1,
 rel='''{ S[p,r] -> S[a,b] : (r >= p+2 and a = 2p+2 and b = r-p-1) or (r = p and a = 2 and b = 4p+1) or (r < p and a = p-r and b = 4r+2) }''',
 halt='{ S[p,r] : r = p+1 }', universe='{ S[p,r] : p >= 0 and r >= 0 }', start='{ S[2,1] }')

def f_rz(s):
    t, v = s
    if t == 'R':
        n, m = v
        if n % 2 == 0: return ('R', (3*(n//2)+2, m+2))
        if m == 0: return ('Z', (3*(n//2)+6,))
        return ('R', (3*(n//2)+5, m-1))
    (k,) = v
    if k % 2 == 0: return None
    return ('R', (3*(k//2)+2, 1))
add(name='1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA', lean='Macro.lean next', py=f_rz,
 rel='''{ R[n,m] -> R[x,y] : exists h : h >= 0 and ((n = 2h and x = 3h+2 and y = m+2) or (n = 2h+1 and m >= 1 and x = 3h+5 and y = m-1));
   R[n,m] -> Z[x] : exists h : h >= 0 and n = 2h+1 and m = 0 and x = 3h+6;
   Z[k] -> R[x,y] : exists h : h >= 0 and k = 2h+1 and x = 3h+2 and y = 1 }''',
 halt='{ Z[k] : k mod 2 = 0 }', universe='{ R[n,m] : n >= 0 and m >= 0; Z[k] : k >= 0 }', start='{ Z[1] }')

def f_g13(s):
    t, (x, m) = s
    sb = t == 'T'
    if m % 2 == 0:
        if x >= 1: return ('F' if sb else 'T', (x-1, m+4))
        return ('F', ((m+6)//2, 3 if sb else 1))
    if x == 0: return None
    if (m+5)//2 <= x: return (t, (x-(m+5)//2, 2*m+7-(1 if sb else 0)))
    if x+1 == (m+5)//2 and not sb: return ('F', (2*x+3, 1))
    return ('F' if sb else 'T', (2*x+1, m+4-2*x))
add(name='1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD', lean='MapThm.lean mstep (F/T = s false/true)', py=f_g13,
 rel='''{ F[x,m] -> T[a,b] : m mod 2 = 0 and x >= 1 and a = x-1 and b = m+4;
   T[x,m] -> F[a,b] : m mod 2 = 0 and x >= 1 and a = x-1 and b = m+4;
   F[x,m] -> F[a,b] : exists h : m = 2h and x = 0 and a = h+3 and b = 1;
   T[x,m] -> F[a,b] : exists h : m = 2h and x = 0 and a = h+3 and b = 3;
   F[x,m] -> F[a,b] : exists h : m = 2h+1 and x >= 1 and x >= h+3 and a = x-h-3 and b = 2m+7;
   T[x,m] -> T[a,b] : exists h : m = 2h+1 and x >= 1 and x >= h+3 and a = x-h-3 and b = 2m+6;
   F[x,m] -> F[a,b] : exists h : m = 2h+1 and x >= 1 and x+1 = h+3 and a = 2x+3 and b = 1;
   F[x,m] -> T[a,b] : exists h : m = 2h+1 and x >= 1 and x+1 < h+3 and a = 2x+1 and b = m+4-2x;
   T[x,m] -> F[a,b] : exists h : m = 2h+1 and x >= 1 and x < h+3 and a = 2x+1 and b = m+4-2x }''',
 halt='{ F[x,m] : x = 0 and m mod 2 = 1; T[x,m] : x = 0 and m mod 2 = 1 }',
 universe='{ F[x,m] : x >= 0 and m >= 0; T[x,m] : x >= 0 and m >= 0 }', start='{ F[7,1] }')

def f_abc(s):
    a, b, c = s[1]
    if a >= 4: return ('S', (a-2, b+3, c))
    if a == 3: return ('S', (1, b+3, c))
    if a == 1 and b >= 3 and c >= 1: return ('S', (b+1, 4, c-1))
    if a == 1 and b == 1 and c >= 1: return ('S', (2, 4, c-1))
    if a == 1 and b >= 3 and c == 0: return ('S', (b+1, 3, 0))
    if a == 2 and c >= 3: return ('S', (b+6, 4, c-3))
    if a == 2 and c == 2: return ('S', (b+6, 3, 0))
    if a == 2 and c == 1: return ('S', (b+5, 3, 0))
    if a == 2 and c == 0: return ('S', (1, 1, b//2+1)) if b % 2 == 0 else None
    return 'undef'
add(name='1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA', lean='Map.lean next', py=f_abc,
 rel='''{ S[a,b,c] -> S[x,y,z] : (a >= 4 and x = a-2 and y = b+3 and z = c) or (a = 3 and x = 1 and y = b+3 and z = c) or
   (a = 1 and b >= 3 and c >= 1 and x = b+1 and y = 4 and z = c-1) or (a = 1 and b = 1 and c >= 1 and x = 2 and y = 4 and z = c-1) or
   (a = 1 and b >= 3 and c = 0 and x = b+1 and y = 3 and z = 0) or (a = 2 and c >= 3 and x = b+6 and y = 4 and z = c-3) or
   (a = 2 and c = 2 and x = b+6 and y = 3 and z = 0) or (a = 2 and c = 1 and x = b+5 and y = 3 and z = 0) or
   (exists h : a = 2 and c = 0 and b = 2h and x = 1 and y = 1 and z = h+1) }''',
 halt='{ S[a,b,c] : a = 2 and c = 0 and b mod 2 = 1 }', universe='{ S[a,b,c] : a >= 0 and b >= 0 and c >= 0 }', start='{ S[1,1,4] }')

def f_akj(s):
    a, K, j = s[1]
    if K % 2 == 0:
        if a == 0: return None
        return ('S', (a-1, j+3*(K//2)+1, 0))
    if a == 0: return ('S', (2*(j+3*(K//2))+7, 0, 1))
    return ('S', (a-1, j+3*(K//2)+3, 1))
add(name='1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE', lean='Macro.lean mstep (a, K, j)', py=f_akj,
 rel='''{ S[a,K,j] -> S[x,y,z] : exists h : h >= 0 and ((K = 2h and a >= 1 and x = a-1 and y = j+3h+1 and z = 0) or
   (K = 2h+1 and a = 0 and x = 2j+6h+7 and y = 0 and z = 1) or (K = 2h+1 and a >= 1 and x = a-1 and y = j+3h+3 and z = 1)) }''',
 halt='{ S[a,K,j] : a = 0 and K mod 2 = 0 }', universe='{ S[a,K,j] : a >= 0 and K >= 0 and j >= 0 }', start='{ S[3,0,1] }')

def f_xyz(s):
    t, v = s
    if t == 'X':
        a, b, c = v
        if c >= 1:
            if a >= 4: return ('X', (a-3, b+2, c-1))
            if a == 3: return ('X', (1, b+1, c-1))
            if a == 2: return ('X', (2, b+2, c-1))
            if a == 1: return ('Y', (0, b, c-1))
            if b == 0: return ('Z', (0, c-1))
            return ('Y', (0, b-1, c-1))
        if a >= 5: return ('X', (a-5, 0, 2*b+8))
        if a == 4: return ('X', (4, 0, 2*b+6))
        if a == 3: return ('X', (4, 0, 2*b+4))
        if a == 2: return ('X', (0, 0, 2*b+8))
        if a == 1: return ('X', (1, 0, 2*b+4))
        if b == 0: return ('X', (1, 0, 2))
        return ('X', (1, 0, 2*b+2))
    if t == 'Y':
        a, b, c = v
        if b >= 1 and c >= 1: return ('Y', (a+3, b-1, c-1))
        if b == 0 and c >= 1: return ('Z', (a+3, c-1))
        return ('X', (a+3, 1, 2*b+2))
    a, c = v
    if c >= 5: return ('X', (a+7, 0, c-5))
    return [('X', (a+3, 1, 0)), None, ('X', (a+3, 0, 4)), ('X', (a+5, 0, 2)), ('X', (a+5, 0, 4))][c]
add(name='1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD', lean='Model.lean nxt', py=f_xyz,
 rel='''{ X[a,b,c] -> X[x,y,z] : c >= 1 and ((a >= 4 and x = a-3 and y = b+2 and z = c-1) or (a = 3 and x = 1 and y = b+1 and z = c-1) or
     (a = 2 and x = 2 and y = b+2 and z = c-1));
   X[a,b,c] -> Y[x,y,z] : c >= 1 and ((a = 1 and x = 0 and y = b and z = c-1) or (a = 0 and b >= 1 and x = 0 and y = b-1 and z = c-1));
   X[a,b,c] -> Z[x,z] : c >= 1 and a = 0 and b = 0 and x = 0 and z = c-1;
   X[a,b,c] -> X[x,y,z] : c = 0 and ((a >= 5 and x = a-5 and y = 0 and z = 2b+8) or (a = 4 and x = 4 and y = 0 and z = 2b+6) or
     (a = 3 and x = 4 and y = 0 and z = 2b+4) or (a = 2 and x = 0 and y = 0 and z = 2b+8) or (a = 1 and x = 1 and y = 0 and z = 2b+4) or
     (a = 0 and b = 0 and x = 1 and y = 0 and z = 2) or (a = 0 and b >= 1 and x = 1 and y = 0 and z = 2b+2));
   Y[a,b,c] -> Y[x,y,z] : b >= 1 and c >= 1 and x = a+3 and y = b-1 and z = c-1;
   Y[a,b,c] -> Z[x,z] : b = 0 and c >= 1 and x = a+3 and z = c-1;
   Y[a,b,c] -> X[x,y,z] : c = 0 and x = a+3 and y = 1 and z = 2b+2;
   Z[a,c] -> X[x,y,z] : (c >= 5 and x = a+7 and y = 0 and z = c-5) or (c = 0 and x = a+3 and y = 1 and z = 0) or
     (c = 2 and x = a+3 and y = 0 and z = 4) or (c = 3 and x = a+5 and y = 0 and z = 2) or (c = 4 and x = a+5 and y = 0 and z = 4) }''',
 halt='{ Z[a,c] : c = 1 }', universe='{ X[a,b,c] : a >= 0 and b >= 0 and c >= 0; Y[a,b,c] : a >= 0 and b >= 0 and c >= 0; Z[a,c] : a >= 0 and c >= 0 }',
 start='{ X[2,0,2] }')

def f_ijJ(s):
    t, (i, j) = s
    J = t == 'T'
    if i == j or i+1 == j: return None
    if j+2 <= i: return (t, (i-j-1, 3*j+(3 if J else 2)))
    if i == j+1: return ('F', (3*i, 1)) if J else ('T', (3*i-3, 3))
    if i+2 == j: return ('T', (3*i+3, 3)) if J else ('F', (3*i+3, 1))
    return ('F' if J else 'T', (j-i-2, 3*i+(5 if J else 3)))
add(name='1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE', lean='Round.lean next (F/T = J)', py=f_ijJ,
 rel='''{ F[i,j] -> F[a,b] : j+2 <= i and a = i-j-1 and b = 3j+2; T[i,j] -> T[a,b] : j+2 <= i and a = i-j-1 and b = 3j+3;
   F[i,j] -> T[a,b] : i = j+1 and a = 3i-3 and b = 3; T[i,j] -> F[a,b] : i = j+1 and a = 3i and b = 1;
   F[i,j] -> F[a,b] : j = i+2 and a = 3i+3 and b = 1; T[i,j] -> T[a,b] : j = i+2 and a = 3i+3 and b = 3;
   F[i,j] -> T[a,b] : j >= i+3 and a = j-i-2 and b = 3i+3; T[i,j] -> F[a,b] : j >= i+3 and a = j-i-2 and b = 3i+5 }''',
 halt='{ F[i,j] : j = i or j = i+1; T[i,j] : j = i or j = i+1 }',
 universe='{ F[i,j] : i >= 1 and j >= 1; T[i,j] : i >= 1 and j >= 2 }', start='{ F[3,1] }')

def f_kuv(s):
    k, (u, v) = s
    P = k == 'P'
    if u == v or u == v+1: return None
    if u < v: return (k, (3*u+(2 if P else 3), v-u-1))
    return ('Q' if P else 'P', (3*v+(3 if P else 5), u-v-2))
add(name='1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD', lean='Macro.lean next', py=f_kuv,
 rel='''{ P[u,v] -> P[a,b] : u < v and a = 3u+2 and b = v-u-1; Q[u,v] -> Q[a,b] : u < v and a = 3u+3 and b = v-u-1;
   P[u,v] -> Q[a,b] : u >= v+2 and a = 3v+3 and b = u-v-2; Q[u,v] -> P[a,b] : u >= v+2 and a = 3v+5 and b = u-v-2 }''',
 halt='{ P[u,v] : u = v or u = v+1; Q[u,v] : u = v or u = v+1 }',
 universe='{ P[u,v] : u >= 0 and v >= 0; Q[u,v] : u >= 0 and v >= 0 }', start='{ P[3,0] }')

def f_emap(s):
    sd, (n, k) = s
    oth = 'D' if sd == 'A' else 'A'
    dc, cc = (6, 1) if sd == 'A' else (7, 3)
    if k == 0: return (oth, (n+3, 0)) if n % 2 == 0 else ('D', (cc, (n+1)//2))
    if n % 2 == 0: return (oth, (n+7, 0)) if k == 1 else (oth, (n+4, k-1))
    if k == 1: return None
    if 2*k > n+5: return (sd, (2*n+dc, k-(n+5)//2))
    if 2*k == n+5: return (sd, (2*n+dc+3, 0))
    return (oth, (n+6-2*k, 2*k))
def _emap_rel():
    parts = []
    for sd, oth, dc, cc in (('A', 'D', 6, 1), ('D', 'A', 7, 3)):
        parts += [f'{sd}[n,k] -> {oth}[a,b] : k = 0 and n mod 2 = 0 and a = n+3 and b = 0',
                  f'{sd}[n,k] -> D[a,b] : exists h : k = 0 and n = 2h+1 and a = {cc} and b = h+1',
                  f'{sd}[n,k] -> {oth}[a,b] : k = 1 and n mod 2 = 0 and a = n+7 and b = 0',
                  f'{sd}[n,k] -> {oth}[a,b] : k >= 2 and n mod 2 = 0 and a = n+4 and b = k-1',
                  f'{sd}[n,k] -> {sd}[a,b] : exists h : n = 2h+1 and k >= 2 and 2k > n+5 and a = 2n+{dc} and b = k-h-3',
                  f'{sd}[n,k] -> {sd}[a,b] : n mod 2 = 1 and k >= 2 and 2k = n+5 and a = 2n+{dc+3} and b = 0',
                  f'{sd}[n,k] -> {oth}[a,b] : n mod 2 = 1 and k >= 2 and 2k < n+5 and a = n+6-2k and b = 2k']
    return '{ ' + '; '.join(parts) + ' }'
add(name='1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB', lean='Map.lean emap', py=f_emap, rel=_emap_rel(),
 halt='{ A[n,k] : n mod 2 = 1 and k = 1; D[n,k] : n mod 2 = 1 and k = 1 }',
 universe='{ A[n,k] : n >= 0 and k >= 0; D[n,k] : n >= 0 and k >= 0 }', start='{ D[3,0] }')

def f_spqt(s):
    t, v = s
    def overflow(pp, z, r):
        if pp == 0: return ('s', (4*z+1,)) if r == 0 else ('s', (4*z+7,))
        if pp % 2 == 1: return ('p', (2*(pp//2)+3, 4*z+2)) if r == 0 else ('t', (pp//2, 2*z+2))
        return ('q', (pp//2-1, 2*z+3)) if r == 0 else ('s', (4*(pp//2-1)+4*z+11,))
    if t == 's': return ('p', (0, v[0]+6))
    if t == 'p':
        a, m = v
        if 2*a+9 <= m: return ('p', (2*a+6, m-(2*a+9)))
        if m == 0: return None
        if m == 1: return ('s', (2*a+7,)) if a % 2 == 0 else ('q', (a//2+1, 1))
        if m == 2: return ('t', (a//2+1, 0)) if a % 2 == 0 else ('s', (2*a+9,))
        return overflow(a+2-(m-3)//2, (m-3)//2, (m-3) % 2)
    if t == 'q':
        u, c = v
        if c >= 4: return ('p', (2*u+8, 2*c-8))
        return [('s', (4*u+11,)), ('q', (0, 2*u+5)), ('p', (3, 4*u+10)), ('s', (4*u+13,))][c]
    u, w = v
    return ('q', (0, 2*u+w+5))
add(name='1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA', lean='Map.lean F', py=f_spqt,
 rel='''{ s[x] -> p[a,m] : a = 0 and m = x+6;
   p[a,m] -> p[x,y] : m >= 2a+9 and x = 2a+6 and y = m-2a-9;
   p[a,m] -> s[x] : m = 1 and a mod 2 = 0 and x = 2a+7;
   p[a,m] -> q[x,y] : exists h : m = 1 and a = 2h+1 and x = h+1 and y = 1;
   p[a,m] -> t[x,y] : exists h : m = 2 and a = 2h and x = h+1 and y = 0;
   p[a,m] -> s[x] : m = 2 and a mod 2 = 1 and x = 2a+9;
   p[a,m] -> s[x] : exists z, r : m = 3+2z+r and 0 <= r <= 1 and 3 <= m < 2a+9 and a+2 = z and ((r = 0 and x = 4z+1) or (r = 1 and x = 4z+7));
   p[a,m] -> p[x,y] : exists z, g : m = 3+2z and 3 <= m < 2a+9 and a+2-z = 2g+1 and x = 2g+3 and y = 4z+2;
   p[a,m] -> t[x,y] : exists z, g : m = 4+2z and 3 <= m < 2a+9 and a+2-z = 2g+1 and x = g and y = 2z+2;
   p[a,m] -> q[x,y] : exists z, g : m = 3+2z and 3 <= m < 2a+9 and g >= 1 and a+2-z = 2g and x = g-1 and y = 2z+3;
   p[a,m] -> s[x] : exists z, g : m = 4+2z and 3 <= m < 2a+9 and g >= 1 and a+2-z = 2g and x = 4g+4z+7;
   q[u,c] -> p[x,y] : c >= 4 and x = 2u+8 and y = 2c-8;
   q[u,c] -> s[x] : (c = 0 and x = 4u+11) or (c = 3 and x = 4u+13);
   q[u,c] -> q[x,y] : c = 1 and x = 0 and y = 2u+5;
   q[u,c] -> p[x,y] : c = 2 and x = 3 and y = 4u+10;
   t[u,v] -> q[x,y] : x = 0 and y = 2u+v+5 }''',
 halt='{ p[a,m] : m = 0 }', universe='{ s[x] : x >= 0; p[a,m] : a >= 0 and m >= 0; q[u,c] : u >= 0 and c >= 0; t[u,v] : u >= 0 and v >= 0 }',
 start='{ s[7] }')

def f_phase(s):
    t, v = s
    if t == 'N': return ('P', (1, v[0]))
    K, m = v
    if m == 0: return None
    if 2*K+6 <= m: return ('P', (2*K+4, m-2*K-6))
    return ('N', (2*K+3*m+2,))
add(name='1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE', lean='Orbit.lean phase/next (N = next input, P = inner phase)', py=f_phase,
 rel='''{ N[n] -> P[1,n]; P[K,m] -> P[a,b] : m >= 1 and m >= 2K+6 and a = 2K+4 and b = m-2K-6;
   P[K,m] -> N[x] : m >= 1 and m < 2K+6 and x = 2K+3m+2 }''',
 halt='{ P[K,m] : m = 0 }', universe='{ N[n] : n >= 0; P[K,m] : K >= 0 and m >= 0 }', start='{ N[22] }')

def f_ph(s):
    t, v = s
    if t == 'N':
        return ('P', (v[0]-1, 0, 0)) if v[0] >= 1 else 'undef'
    K, i, m = v
    if m == 0:
        if K == 0: return ('N', (4*i+7,))
        if K == 1: return ('N', (4*i+10,))
        if K == 2: return None
        if K == 3: return ('N', (2*i+9,))
        return ('P', (K-4, 0, 2*i+5))
    if K == 0: return ('N', (4*i+m+7,))
    return ('P', (K-1, i+1, m-1))
add(name='1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE', lean='Phase1.lean ph/next', py=f_ph,
 rel='''{ N[n] -> P[K,i,m] : n >= 1 and K = n-1 and i = 0 and m = 0;
   P[K,i,m] -> N[x] : m = 0 and ((K = 0 and x = 4i+7) or (K = 1 and x = 4i+10) or (K = 3 and x = 2i+9));
   P[K,i,m] -> P[a,b,c] : m = 0 and K >= 4 and a = K-4 and b = 0 and c = 2i+5;
   P[K,i,m] -> N[x] : m >= 1 and K = 0 and x = 4i+m+7;
   P[K,i,m] -> P[a,b,c] : m >= 1 and K >= 1 and a = K-1 and b = i+1 and c = m-1 }''',
 halt='{ P[K,i,m] : K = 2 and m = 0 }', universe='{ N[n] : n >= 1; P[K,i,m] : K >= 0 and i >= 0 and m >= 0 }', start='{ N[1] }')

def f_g2(s):
    t, v = s
    if t == 'N': return ('G', (v[0]-1, 2)) if v[0] >= 1 else 'undef'
    b, c = v
    if b == 0: return ('N', (c+2,)) if c % 2 == 0 else ('N', ((3*c+9)//2,))
    if b % 2 == 0: return ('N', (c+3*(b//2)+2,))
    if b == 1: return None
    return ('G', ((b-3)//2, c+(b-3)//2+4))
add(name='1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB', lean='Macro.lean g/f', py=f_g2,
 rel='''{ N[n] -> G[b,c] : n >= 1 and b = n-1 and c = 2;
   G[b,c] -> N[x] : b = 0 and ((c mod 2 = 0 and x = c+2) or (exists h : c = 2h+1 and x = 3h+6));
   G[b,c] -> N[x] : exists h : h >= 1 and b = 2h and x = c+3h+2;
   G[b,c] -> G[y,z] : exists h : h >= 0 and b = 2h+3 and y = h and z = c+h+4 }''',
 halt='{ G[b,c] : b = 1 }', universe='{ N[n] : n >= 1; G[b,c] : b >= 0 and c >= 0 }', start='{ N[4] }')

def f_epoch(s):
    t, v = s
    if t == 'E':
        c = v[0]
        return ('L', (c//4, 3, 5, c % 4))
    n, u, x, r = v
    if n >= 1:
        q = x+u+4
        return ('L', (n-1, 2+q % 2, 3*(q//2)-1, r))
    if r == 3: return ('E', (2*x+4+2*u,))
    if (r == 0 and u == 3) or (r == 1 and u == 2): return ('E', (2*x+5,))
    return None
add(name='1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF', lean='Phase.lean ph/phN/endv/ends (L = phN loop)', py=f_epoch,
 rel='''{ E[c] -> L[n,u,x,r] : c = 4n+r and 0 <= r <= 3 and u = 3 and x = 5;
   L[n,u,x,r] -> L[a,b,y,s] : exists g, e : n >= 1 and a = n-1 and s = r and x+u+4 = 2g+e and 0 <= e <= 1 and b = 2+e and y = 3g-1;
   L[n,u,x,r] -> E[c] : n = 0 and ((r = 3 and c = 2x+4+2u) or (r = 0 and u = 3 and c = 2x+5) or (r = 1 and u = 2 and c = 2x+5)) }''',
 halt='{ L[n,u,x,r] : n = 0 and r <= 2 and not ((r = 0 and u = 3) or (r = 1 and u = 2)) }',
 universe='{ E[c] : c >= 0; L[n,u,x,r] : n >= 0 and 2 <= u <= 3 and x >= 0 and 0 <= r <= 3 }', start='{ E[3] }')
