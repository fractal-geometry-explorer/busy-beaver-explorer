"""Carry.lean helpers: (1) check the phase-7 carry transducer pT against direct simulation for random tails;
(2) generate the chains from each phase of the 3-word end counter to phase 7 (clean end: counter, then the row).
Usage: python3 carry_chains.py        -> print the generated Lean block
       python3 carry_chains.py --check -> run (1) and check that lean/Carry.lean contains the block from (2)."""
import sys, os, random
TT = "1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC".split('_')
T = {}
for s, x in enumerate('ABCDEF'):
    for b in range(2):
        y = TT[s][3*b:3*b+3]
        T[(x, b)] = None if y[0] == '-' else (int(y[0]), 1 if y[1] == 'R' else -1, y[2])
PK=[''.join(str((x>>k)&1) for k in range(12)) for x in [2595,2995,3003,2851,2611,2619,2979,2867,2875]]
def L(s): return '['+', '.join('true' if c=='1' else 'false' for c in s)+']'
def seg(t,h,st):
    n=0
    while 0<=h<12:
        o=T[(st,t[h])]; t[h],d,st=o; h+=d; n+=1
    return h,st,n
out=[]; names={}
def wname(s):
    if s in PK: return 'pk 3 %d'%PK.index(s)
    if s not in names: names[s]='W%d'%len(names); out.append('def %s : List Bool := %s'%(names[s],L(s)))
    return names[s]
lem=[]; chains=[]
for i in range(9):
    P=PK[i]; sends=[]
    while True:
        if P==PK[7]: break
        t=[int(c) for c in P]; h,st,n=seg(t,0,'A'); pieces=[]; trips=0
        cur=('A',P)
        while h==12:
            assert st=='F'
            Xr=''.join(map(str,t))[::-1]
            pieces.append((cur,'F',Xr,n)); trips+=1
            h,st,n=seg(t,11,'C'); cur=('C',Xr)
        assert h==-1 and st=='D', (i,P,h,st)
        P2=''.join(map(str,t)); pieces.append((cur,'D',P2,n))
        sends.append((P,P2,trips,pieces)); P=P2
    chains.append((i,sends))
# emit
src=[]
def rt(k): return 'Rt m' if k==0 else 'Rt (m + %d)'%k
k=0; sendlem={}
for i,sends in chains:
    for (P,P2,trips,pieces) in sends:
        if (P,P2) in sendlem: continue
        nm='snd%d'%len(sendlem); sendlem[(P,P2)]=(nm,trips)
        ls=[]
        for j,(cur,kind,res,n) in enumerate(pieces):
            src_c = ('⟨L, app (%s) R, .A⟩'%wname(cur[1])) if cur[0]=='A' else ('(onL (app (%s) L) R .C)'%wname(cur[1]))
            dst = ('⟨app (%s) L, R, .F⟩'%wname(res)) if kind=='F' else ('onL L (app (%s) R) .D'%wname(res))
            pn='%s_%d'%(nm,j); src.append('theorem %s (L R : Tape) : steps %d %s = some (%s) := rfl'%(pn,n,src_c,dst)); ls.append((pn,kind))
        # composed proof
        body='Reaches.refl _'; 
        # build from the end
        mm=['m']
        expr=None
        def build(j,mexp):
            pn,kind=ls[j]
            if kind=='D': return 'R_of (%s _ _) (Reaches.refl _)'%pn
            return 'R_of (%s _ _) ((rowTrip (%s) _).trans (%s))'%(pn,mexp,build(j+1,mexp+' + 1'))
        pr=build(0,'m')
        src.append('theorem %s (m : Nat) : RB .A (app (%s) (Rt m)) (app (%s) (%s)) := by\n  intro L\n  obtain ⟨k, hk⟩ := (%s : Reaches ⟨L, app (%s) (Rt m), .A⟩ (onL L (app (%s) (%s)) .D))\n  exact ⟨k, .D, Or.inr rfl, hk⟩'%(nm,wname(P),wname(P2),rt(trips),pr,wname(P),wname(P2),rt(trips)))
for i,sends in chains:
    tot=sum(s[2] for s in sends); c=len(sends)
    # chain proof
    def cb(j,mexp):
        if j==c: return '.nil _'
        nm,tr=sendlem[(sends[j][0],sends[j][1])]
        return '.cons (%s (%s)) (%s)'%(nm,mexp,cb(j+1,mexp+' + %d'%tr if tr else mexp))
    src.append('/-- Phase %d: %d A-send(s) to phase 7, the row %d word(s) longer. -/\ntheorem chain%d (m : Nat) :\n    Sends (List.replicate %d .A) (app (pk 3 %d) (Rt m)) (app (pk 3 7) (%s)) :=\n  %s'%(i,c,tot,i,c,i,rt(tot),cb(0,'m')))
    print(i,c,tot,[ (s[2]) for s in sends],file=sys.stderr) if __name__=='__main__' and '--check' not in sys.argv else None
GEN='\n'.join(out)+'\n\n'+'\n'.join(src)+'\n'

TW = {0: '1000', 1: '1001', 2: '1011'}
def qT(ds):
    if not ds: return [0]
    if ds[0] == 0: return [2] + ds[1:] + [1]
    if ds[0] == 1: return [0] + ds[1:] + [1]
    return [1] + qT(ds[1:])
def pT(ds):
    if not ds: return [2]
    if ds[0] == 1: return [2] + ds[1:] + [1]
    if ds[0] == 0: return [1] + qT(ds[1:])
    return [0] + qT(ds[1:])
def asend_end(s):
    t = dict(enumerate(map(int, s))); h = 0; st = 'A'; n = 0
    while h >= 0:
        o = T[(st, t.get(h, 0))]
        if o is None or n > 10**6: return None
        t[h], d, st = o; h += d; n += 1
    return st, ''.join(str(t.get(i, 0)) for i in range(max(t) + 1)).rstrip('0')
def check_transducer(trials=3000):
    random.seed(1)
    for _ in range(trials):
        ds = [random.randint(0, 2) for _ in range(random.randint(0, 7))]; m = random.randint(1, 4)
        r = asend_end(PK[7] + ''.join(TW[d] for d in ds) + '1001' * m + '1')
        e = PK[7] + ''.join(TW[d] for d in pT(ds)) + '1001' * (m - 1) + '1'
        assert r == ('D', e), (ds, m, r, e)
    print('transducer: %d random tails agree' % trials)
if __name__ == '__main__':
    if '--check' in sys.argv:
        check_transducer()
        src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean', 'Carry.lean')).read()
        assert GEN in src, 'lean/Carry.lean does not contain the generated chains'
        print('chains: Carry.lean matches the generator')
    else:
        print(GEN, end='')
