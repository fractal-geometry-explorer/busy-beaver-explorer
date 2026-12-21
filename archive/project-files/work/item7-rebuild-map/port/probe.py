import sys
sys.path.insert(0, '/home/user/work/port')
import survey as S
from survey2 import parse
def show(N, L, n):
    v = S.trace(N, n)
    print('N   ', bin(N)[2:])
    for x in v:
        if x[0] == 'clean':
            suf, w, ok = parse(x[2])
            ws = x[2][1:len(x[2]) - len(suf)]
            digs = ''.join('1' if ws[k:k+5] == '00001' else '0' for k in range(0, len(ws), 5))
            print('clean', x[1], suf, '1' + digs)
        else:
            print(x)
import random
random.seed(5)
for low in ['001', '00001', '0001001', '1000001', '0100001', '000000001']:
    N = (1 << 20) | (random.getrandbits(12) << 9) | int(low, 2)
    show(N, 21, 22)
