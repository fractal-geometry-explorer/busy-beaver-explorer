import collections,sys
def P(s):
    i=s.index('[');head=s[:i].rstrip(',').split(','); rest=s[i:]
    rs,es=rest.split('],[')
    rs=[int(x) for x in rs.strip('[]').split(',') if x.strip()]; es=[int(x) for x in es.strip('[]').split(',') if x.strip()]
    return list(map(int,head)),rs,es
D=collections.defaultdict(list)
for l in open(sys.argv[1]):
    t,k,a,b=l.strip().split(';'); D[k].append((P(a),P(b)))
