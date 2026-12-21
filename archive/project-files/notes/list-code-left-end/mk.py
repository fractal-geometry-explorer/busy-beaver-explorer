# Left: 0* then (1{2,} 0)* 1*   states: 0 blank,1 one1,2 ones>=2,3 after sep0
L={0:(0,1),1:(-1,2),2:(3,2),3:(-1,1)}
open('Lsimple.dfa','w').write("4 0\n"+"".join(f"{L[i][0]} {L[i][1]}\n" for i in range(4)))
# Right: reading far right inward: 0*, then no 0 1 0. states: 0 blank(prev 0 at start, treat as 0),1 last=1 after 0 (lone candidate),2 last=1 run>=2,3 last=0
# from blank: 0->0, 1->1 ; state1 (single 1 preceded by 0): 0-> dead(010) , 1->2 ; state2: 0->3, 1->2 ; state3: 0->3, 1->1
R={0:(0,1),1:(-1,2),2:(3,2),3:(3,1)}
open('Rsimple.dfa','w').write("4 0\n"+"".join(f"{R[i][0]} {R[i][1]}\n" for i in range(4)))
