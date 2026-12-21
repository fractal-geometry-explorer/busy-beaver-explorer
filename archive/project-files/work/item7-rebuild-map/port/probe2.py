import sys
sys.path.insert(0, '/home/user/work/port')
import survey as S
def show(N, n):
    v = S.trace(N, n)
    print('N', bin(N)[2:])
    for x in v:
        if x[0] == 'clean':
            b = x[2]
            # group from the right end in 5s after removing sentinel
            print('  ', x[1], b[:1], ' '.join(b[1:][k:k+5] for k in range(0, len(b) - 1, 5)))
        else: print('  ', x)
show(int('1' + '0101' + '0001', 2), 10)
show(int('1' + '0101' + '1101', 2), 10)
show(int('1' + '0101' + '0011', 2), 10)
