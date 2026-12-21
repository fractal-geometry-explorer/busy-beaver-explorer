import h2,time,sys,pickle
M='1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC'
key=pickle.load(open('/tmp/claude-0/hres/key20.pkl','rb'))
big=[int(x) for x in sys.argv[1].split(',')]
h=h2.make(M,30,key,big)
last=None
for i in range(int(sys.argv[2])):
    if not h.sample_step(): print('HALT'); break
    s=h2.Snap(h.run)
    print(i, h.run.steps, h2.show(s.key,s.big)[:int(sys.argv[3])])
