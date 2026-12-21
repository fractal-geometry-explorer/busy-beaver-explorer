import os, sys
sys.path.insert(0, "/home/user/busy-beaver-explorer/tools/py")
from bbtools.symtm import prove
M=sys.argv[1]
R=[
 ("read_one","L 0 1 0 D> 1 0 1 R","L B> 0 0 0 0 0 1 R"),
 ("read_hole","L 0 1 0 D> 1 0 0 R","L B> 0 0 0 0 0 0 R"),
 ("read_zero","L 0 1 0 D> 0 0 0 R","L F> 0 0 0 1 0 1 R"),
 ("read_carry_zero","L 0 1 0 D> (001)^n 0 0 1 0 0 0 R","L F> 0 0 0 (000)^n 0 0 0 1 0 1 R"),
 ("read_carry_one","L 0 1 0 D> (001)^n 0 0 1 1 0 1 R","L F> 0 0 0 (000)^n 1 0 0 0 0 1 R"),
 ("read_carry_hole","L 0 1 0 D> (001)^n 0 0 1 1 0 0 R","L F> 0 0 0 (000)^n 1 0 0 0 0 0 R"),
 ("mk_first","L 0 1 0 D> 0 1 0 1 R","L 0 1 0 0 0 1 0 D> R"),
 ("mk_in","L 0 1 0 D> (001)^n 0 0 1 0 1 0 1 R","L 0 1 (101)^n 1 0 1 0 0 0 1 0 D> R"),
 ("glue_base_B","L 0 1 0 0 B> 0 0 0 R","L B> 0 0 1 0 1 0 1 R"),
 ("glue_base_F","L 0 1 0 0 F> 0 0 0 R","L B> 0 0 1 0 1 0 1 R"),
 ("glue_again","L 0 1 0 0 B> 0 0 1 R","L 0 1 0 1 0 1 0 D> R"),
 ("glue_last","L 0 1 0 1 B> 0 0 1 R","L B> 0 0 1 0 1 0 1 R"),
 ("glue_carry_B","L 0 1 (101)^n 1 0 1 0 0 B> 0 0 0 R","L F> 0 0 0 (000)^n 1 0 1 0 1 0 1 R"),
 ("glue_carry_F","L 0 1 (101)^n 1 0 1 0 0 F> 0 0 0 R","L F> 0 0 0 (000)^n 1 0 1 0 1 0 1 R"),
 ("glue_carry_again","L 0 1 (101)^n 1 0 1 0 0 B> 0 0 1 R","L 0 1 (101)^n 1 0 1 0 1 0 1 0 D> R"),
 ("glue_carry_last","L 0 1 (101)^n 1 0 1 0 1 B> 0 0 1 R","L F> 0 0 0 (000)^n 1 0 1 0 1 0 1 R"),
]
for name,s,e in R:
    try:
        t,fin=prove(M,name,s,e)
        print("OK",name,fin)
    except Exception as ex:
        print("FAIL",name,type(ex).__name__,str(ex)[:300])
