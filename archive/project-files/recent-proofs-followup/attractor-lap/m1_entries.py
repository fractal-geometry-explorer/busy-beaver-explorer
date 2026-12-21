"""Hubs [1, M, n] with n < 2^20 of the marker map of 1RB1LE_..._---1RC, one line per new bit length L of M:
   iteration, L, c = 2^L - M, n, n + 4L, c - n.  usage: python3 m1_entries.py ITERATIONS"""
import sys
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/py')
from map import F
N=int(float(sys.argv[1]))
G=[1,1,1]; lastL=None
for it in range(N):
    G=F(G)
    if len(G)==3 and G[0]==1 and G[2] < 2**20 and G[1].bit_length()>40:
        M,n=G[1],G[2]; L=M.bit_length()
        if L!=lastL:
            print(it, L, 2**L-M, n, n+4*L, (2**L-M) - n, flush=True)
            lastL=L
