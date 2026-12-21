from law import *
from tk2 import tok
import sys
def show(T,u,K):
    r=findlaw(T,u,K)
    if r is None: return None
    kind,j,v=r
    return (kind,j,' '.join(tok(v)) if v else '')
for b in range(4):
    E=['010001010','110001010','010011010','110011010'][b]
    dd=['01010'+'01010','11010'+'01010','01010'+'11010','11010'+'11010'][b]
    for mk,name in [('10','P'),('010','Q')]:
        print(f'--- {name} into E{b} (S) vs d{b%2} d{b//2} (L)')
        for K in range(1,13):
            print(K, 'S:',show(S,mk+E,K),' | L:',show(L49,mk+dd,K))
