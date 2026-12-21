import sys; sys.path.insert(0,'/tmp/t4v/s')
from tr import *
tabs={'T3':"1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0LB---",'T4':"1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0RA---",
 'V3':"1RB1RA_1LC0RD_1LD1LB_1LF0LE_0LB1LE_0RA---",'V4':"1RB1RA_1LC0RD_1LD1LB_1LF0LE_0LB1RF_0RA---"}
for nm,t in tabs.items():
    TM=mk(t); print('==',nm)
    print(' collision ',run(TM,CfgL([0,0,1,1,0,1],[]))[:3])
    print(' collide   ',run(TM,CfgR([],[1,0]+D(0)+D(0)))[:3])
    for b in range(3): print(' finishP',b,run(TM,CfgL([1,0]*(1+b)+[0,1]+S(0),[]))[:3])
    for m in range(3): print(' defect0',m,run(TM,CfgR([],[1,0]+D(0)+[1]+[1,1]*m+[0]))[:3])
