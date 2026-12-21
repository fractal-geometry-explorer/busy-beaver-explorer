# Extended FAR grid: only parameter points NOT in mxdys's default ucb_gen.py
T=10000000
out=[]
def act(s): out.append('Action 0 0 0\n'+s)
ns_big=[28,32,36,40,48]
# CPS_LRU
for LRUH in [1,2,3,4,6,8,12,16,20,24,32]:
    for H in range(0,5):
        for tH in range(0,5):
            if H+tH+1>=LRUH: continue
            default = LRUH<=16 and H<=2 and tH<=2
            for n in list(range(1,25))+ns_big:
                if default and n<=24: continue
                act(f'FAR CPS_LRU maxT {T} LRUH {LRUH} H {H} tH {tH} n {n} run')
# RWL_mod (also mnc 3, tH>0)
for H in [1,2,3,4,6,8,12,16,20,24,32]:
    for mod in range(1,13):
        for mnc in [2,3]:
            for tH in [0,1,2]:
                if tH>H: continue
                default = H<=16 and mod<=6 and mnc==2 and tH==0
                for n in list(range(1,25))+ns_big:
                    if default and n<=24: continue
                    act(f'FAR RWL_mod maxT {T} H {H} tH {tH} mnc {mnc} mod {mod} n {n} run')
# RNGS_mod / RS_mod (never in the default grid)
for H in [2,4,8,16]:
    for mod in [1,2,3,4,6]:
        for NG in [1,2,3,4,6]:
            for n in [1,2,3,4,6,8,12,16,24]:
                act(f'FAR RNGS_mod maxT {T} H {H} mnc 2 mod {mod} NG_n {NG} bs_n 0 n {n} run')
                act(f'FAR RS_mod maxT {T} H {H} mnc 2 mod {mod} NG_n {NG} n {n} run')
# NG / NG1
for NG in range(1,9):
    for n in [1,2,3,4,6,8,12,16,24,32]:
        act(f'FAR NG1 maxT {T} NG_n {NG} n {n} run')
        for tH in [0,1,2]:
            for pm in [1,2,3]:
                act(f'FAR NG maxT {T} NG_n {NG} tH {tH} pos_mod {pm} n {n} run')
print('\n'.join(out))
