"""compare the newest checkpoints of the two *-startwin-1e1000 jobs (or any two firstblock jobs with hashes):
usage compare.py JOB_A JOB_C"""
import sys, os, pickle
J = '/mnt/project-files/jobs/'
def load(j):
    g = sorted(os.listdir(J + j + '/gen'))[-1]
    return pickle.load(open(J + j + '/gen/' + g + '/state.pkl', 'rb'))
A, C = load(sys.argv[1])['log'], load(sys.argv[2])['log']
off = None
for i, a in enumerate(A):
    for j, c in enumerate(C):
        if a[2] > 1 and c[1] == a[1] + 16 and c[5] == a[5]:
            off = j - i; break
    if off is not None: break
agree, part = 0, None
for k in range(i, len(A)):
    if not (0 <= k + off < len(C)): break
    a, c = A[k], C[k + off]
    if c[1] == a[1] + 16 and c[5] == a[5]: agree += 1
    else: part = k; break
ch = [(A[k][0], A[k][1], A[k][4][1], A[k + 1][1]) for k in range(15, len(A) - 1) if A[k + 1][1] != A[k][1]]
print('offset', off, 'from A event', i, 'agree', agree, 'PART at A event %s' % part if part is not None else 'no parting',
      'A events', len(A), 'last step digits', A[-1][3], 'first-block changes after 15 (event, b1, b2, new b1):', ch)
