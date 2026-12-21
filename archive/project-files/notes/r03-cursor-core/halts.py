import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py')
import engine
e0=sys.argv[1]
engine.T[('E',0)]=(1,1 if e0[1]=='R' else -1,e0[2])
import scan
scan.cmd_halts(int(sys.argv[2]) if len(sys.argv)>2 else 10)
