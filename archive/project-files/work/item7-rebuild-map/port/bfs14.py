import sys, random, collections; sys.path.insert(0,'/home/user/work/port')
import probe14
def sample(st, T, rnd):
    flags, suf = st; out = collections.Counter()
    for t in range(T):
        low = ''.join(rnd.choice('01') for _ in range(14))
        X = '1001' + '0' * 4 + low[::-1]
        r = probe14.step(flags, suf, X, [rnd.randint(0,1) for _ in range(3)] + [1] + [0] * 40)
        if r[0] != 'V': out[('HALT/None',)] += 1; continue
        d = probe14.describe(X, r[3])
        if d[0] == 'R':
            out[(low[:d[1]], '->', 'R', r[2], d[2], d[3])] += 1
        elif d[0] == 'J':
            out[(low[:d[1]] if d[1] <= 14 else low + '..', '->', 'J', r[2], d[2])] += 1
        else: out[('?', r[2]) + d[1:]] += 1
    return out
if __name__ == '__main__':
    rnd = random.Random(5)
    todo = [('00', '1'), ('00', '0')]; seen = set(todo)
    while todo:
        st = todo.pop(0)
        res = sample(st, int(sys.argv[1]), rnd)
        print('STATE', st, sum(res.values()))
        for k, v in sorted(res.items(), key=lambda kv: kv[0]):
            print('   ', v, k)
            if len(k) > 3 and k[2] == 'R':
                ns = (k[3], k[4])
                if ns not in seen and len(seen) < 30: seen.add(ns); todo.append(ns)
