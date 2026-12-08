"""Check the level model (py/levelmodel.py) against the exact run of py/msim.py: every gap jump that makes rounds
or stops a cut leaf (k >= 0), from the start of epoch A = 1783 (step 9,898,546) to the start of epoch
A = 264,027,761 (step 133,754,483,676,000,994), in order, as (A, b, zeros ahead), and the epoch sizes.
About 25 s."""
import msim
from levelmodel import Model

S0, S1 = 9898546, 133754483676000994       # epoch starts of A = 1783 and A = 264027761 (msim.epochs)

def main():
    ev = []
    msim.LOG = lambda kind, steps, A, b, z, k: ev.append((kind, steps, A, b, z, k))
    s = msim.Sim(); msim.run(s, until_steps=S1)
    real = [(A, b, z) for kind, st, A, b, z, k in ev if kind == 'gap' and k >= 0 and S0 <= st < S1]
    m = Model(log=True); A = 1783; As = [A]
    while A < 264027761:
        A, d = m.epoch(A); As.append(A)
    mod = [x[2:] for x in m.log if x[1] != 'E']
    same = real == mod
    print('epochs from the model:', As)
    print('gap jumps: run %d, model %d, identical in order: %s' % (len(real), len(mod), same))
    if not same:
        i = next(i for i in range(min(len(real), len(mod))) if real[i] != mod[i])
        print('first difference at %d: run %s model %s' % (i, real[i:i + 3], mod[i:i + 3]))

if __name__ == '__main__':
    main()
