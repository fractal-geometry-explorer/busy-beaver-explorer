"""Concatenate the counted proof's dev files into one busycoq file."""
import re, sys
D = '/mnt/project-files/port-172044/ccoq/'
HDR = open(D + 'header.txt').read()
parts = []
for name in ['CSim', 'CMac', 'CZone', 'CJump', 'CRun', 'CHalt']:
    s = open(D + name + '.v').read()
    out = []
    for line in s.split('\n'):
        if re.match(r'^(From |Import ListNotations|Set Default Goal Selector|Print Assumptions)', line):
            continue
        out.append(line)
    body = '\n'.join(out).strip('\n')
    parts.append('(** * %s *)\n\n%s\n' % (name[1:], body))
txt = HDR + '\nFrom Coq Require Import String.\nFrom Coq Require Import Lists.List Arith PArith NArith ZArith Lia Bool.\n' \
    'Import ListNotations.\nFrom BusyCoq Require Import Individual62.\nSet Default Goal Selector "!".\n\nModule M172044.\n\n' + \
    '\n'.join(parts) + '\nEnd M172044.\n\nPrint Assumptions M172044.halts_172044.\nPrint Assumptions M172044.steps_172044.\n'
open(sys.argv[1], 'w').write(txt)
print(len(txt.split('\n')), 'lines')
