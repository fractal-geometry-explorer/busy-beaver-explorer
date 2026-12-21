import sys, os, pickle, random, collections, time
sys.path.insert(0, '.')
import sweep as S
def issep(g):
    return len(g) > 4 and g[2] == 'w0' and g[3] == 1 and S.isword(g[4]) and (g[4] == 'w1' or g[4].startswith('w10'))
def cut(L):
    for g in list(L.G):
        if g[0] == '^' and len(g) > 1 and S.isrun(g[1]) and issep(g):
            if g[-1] == '$' or len(g) < S.N: L.rec(('^',) + g[2:], ('cut', g))
            else:
                for t in L.nexts(list(g)): L.rec(('^',) + g[2:] + (t,), ('cut', g))
G = pickle.load(open(os.environ['SP'] + '/diff.pkl', 'rb'))[0] if os.environ.get('NG','6')=='6' else set()
L = S.Lang(); L.rec(S.init_toks(300), 'init')
for it in range(int(sys.argv[1])):
    old=set(L.G); a=time.time()
    c = S.Comp(L); succ = c.build(); live = c.trim(succ); c.emit(succ, live, L); cut(L)
    print('round', it+1, len(L.G), 'new', len(L.G-old), 'spurious', len(L.G - G), 'halts', len(c.halts), 'bad', len(L.bad), f'{time.time()-a:.0f}s', flush=True)
    if not L.G - old or c.halts or L.bad or len(L.G)>int(os.environ.get("MAXG",10**9)): break
pickle.dump((L.G, L.par), open(os.environ['SP'] + '/diff2.pkl','wb'))
