import sys, cProfile, pstats; sys.path.insert(0,'.')
import chain2
e=chain2.Engine(sys.argv[1], log=lambda *a: None)
cProfile.run('e.run(int(float(sys.argv[2])))','/tmp/prof.out')
print('t %.3g'%e.t,'ropes',len(e.R.kind),'nodes',len(e.ninfo),'Lmemo',len(e.memo),'Rmemo',sum(len(m) for m in e.Rs.memo), 'Rblocks', len(e.Rs.blocks))
pstats.Stats('/tmp/prof.out').sort_stats('cumtime').print_stats(14)
