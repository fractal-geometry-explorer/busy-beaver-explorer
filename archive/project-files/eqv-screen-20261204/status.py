import json,os
R='/home/user/bbe/holdouts/'
def status(m):
    p=R+m+'/status.json'
    if os.path.exists(p): return json.load(open(p)).get('decision') or 'open'
    return 'not-holdout'
