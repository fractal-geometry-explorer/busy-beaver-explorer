"""Positive control: the published #152 invariant, in fit.py's format, must survive the closure stress test."""
import sys; sys.path.insert(0,'.')
from fractions import Fraction as Fr
from fit import Fitter
from run152 import phi, D, o, i, bits, stepa
E=[[o,o]]
for n in range(26): E.append(phi(E[-1])[0])
f=Fitter([D,o,i],{D:2,o:2,i:'1/2'},phi,E,late=3)
Qw=E[24][:1296]
a=4
for c in Qw: a=stepa(a,c)
bb=(a-2)>>80; tau=bits(bb)
print('len tau',len(tau))
f.P=Qw; f.p=len(Qw); f.S=tau; f.s=len(tau)
t=dict(beta={D:0,o:-2,i:-2},x0=2-Fr(bb,2**384),theta=4,hw={D:1,o:1,i:-1},h=384)
print('late epochs satisfy:',[f.inv(t,w) for w in E[-3:]])
print('stress test (tried, counterexamples):',f.test(t,n=300,seed=3))
