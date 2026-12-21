import sys, json; sys.path.insert(0,'.')
import fast
h,r,s=fast.run('1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---', 10**336)
st,pos,l=h.top[982]
json.dump({'event':982,'step':str(st),'list':l,'next':h.top[983][2]}, open('/mnt/project-files/f05-roundgood/1LC_event982.json','w'))
print(len(l), l[:3], h.top[983][2][:3])
