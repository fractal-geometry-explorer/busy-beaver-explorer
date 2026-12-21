"""Compare the bits of M (P-orbit length) with the tokens of the phase-start word, for real phase starts."""
import sys
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py')
from clock import Clock
M_ = "1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE"
c = Clock(M_)
starts = [l.split() for l in open('/mnt/project-files/word199-ext/phases_131953_1e100.txt') if l.startswith('START')]
def orbit(W):
    cur = bytes(W); k = 0
    while c.Q(k, cur)[0] != 'abn': k += 1
    M = 0
    for j in range(k, -1, -1):
        r = c.Q(j, cur)
        if r[0] != 'abn': cur = (r[0] + cur[r[1]:]).rstrip(b'\0'); M += 1 << j
    return M
for s in starts[int(sys.argv[1]):int(sys.argv[2])]:
    W = s[4]; M = orbit(bytes(int(ch) for ch in W))
    print(s[1], 'M+1 =', bin(M + 1)[2:], ' bits', len(bin(M+1)) - 2)
    print('   W tokens:', '.'.join(str(len(x)) for x in W.split('0')))
