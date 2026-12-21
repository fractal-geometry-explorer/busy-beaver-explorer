import sys, itertools, random
W={'Z':'101010','O':'10','T':'100000','b1_2':'100','b2_1':'110','b1_4':'10000','b2_3':'11000'}
TOPS=[['b1_2'],['b2_1','T'],['b1_2','Z'],['b1_2','O'],['b1_4'],['b2_1','Z'],['b2_1','O'],['b2_3'],['b2_1']]
nd=int(sys.argv[1]); R=[int(x) for x in sys.argv[2].split(',')]
for top in TOPS:
    pre=''.join(W[x] for x in top)
    for n in range(nd+1):
        for walls in itertools.product('ZOT',repeat=n):
            for runs in itertools.product(R,repeat=n+1):
                s=pre+''.join('1000'*r+W[w] for w,r in zip(walls,runs))+'1000'*runs[-1]+'100'
                print(s)
