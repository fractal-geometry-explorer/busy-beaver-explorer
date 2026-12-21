import sys; sys.path.insert(0,'/home/user/w')
from genlean import *
m=Machine.parse('1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---')
s="0^inf D> (1000)^x+6 10010 1000 1001 (1000)^y+8 1001 (1000)^z+6 R"
lean,k=theorem(m,'merge_test',s,'test'); print(k,len(lean))
import gen
