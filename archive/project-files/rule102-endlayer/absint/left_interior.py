# Left neighbour restricted to the interior particle grammar (to be proved on the bulk side):
# only odd groups, even groups (gap 3), 3_0 and 3_2; 3_0 is followed by an even group, 3_2 by an odd group.
from absint import odd, regular
def interior(x):
    return (x[1] == 3) or x in ((3, 0), (3, 2))
def follows_ok(a, b):
    if a == (3, 0):
        return b[1] in (3, -1) and not odd(b[0])
    if a == (3, 2):
        return b[1] in (3, -1) and odd(b[0]) or b == (1, 3)
    return True
def allowed(L, z):
    if not all(interior(x) for x in L):
        return False
    w = L + z[:1]
    return all(follows_ok(a, b) for a, b in zip(w, w[1:]))
