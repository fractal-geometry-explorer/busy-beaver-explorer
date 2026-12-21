import sys, time, os; sys.argv=['x','1','0','0']; sys.path.insert(0,'.')
exec(open('/tmp/w/fl.py').read().split('random.seed')[0])
for top in os.environ['TT'].split(','):
    t=time.time(); print(top, flush(os.environ.get('FH','aaaaaaaa')+top,300000), '%.1fs'%(time.time()-t),flush=True)
