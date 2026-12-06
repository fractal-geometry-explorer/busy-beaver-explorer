#!/usr/bin/env python3
"""Read the shape of each segmented reduction (cryptids PRs 70-74) from its Lean source: the region
kinds of each half-tape (segsL / segsR), which halves are proved nowhere dense, the forbidden factors
used for that (`NoFactor [..]`), the inductive types and their sizes (SegMode = head modes), and the
literal token words. usage: structure.py CRYPTIDS_CHECKOUT OUT.json"""
import re, os, glob, json, sys
D = os.path.join(sys.argv[1], 'BusyBeaver/BB6/Accelerations/SegmentedReduction')
res = {}


def grab(txt, name):
    m = re.search(r'^def ' + name + r'\b.*?(?=^\S)', txt, re.M | re.S)
    return m.group(0) if m else ''


for d in sorted(glob.glob(D + '/M_*/')):
    name = os.path.basename(d.rstrip('/'))[2:].replace('HHH', '---')
    txt = ''.join(open(f).read() + '\n' for f in sorted(glob.glob(d + '*.lean')))
    sL, sR = re.sub(r'\s+', ' ', grab(txt, 'segsL')), re.sub(r'\s+', ' ', grab(txt, 'segsR'))
    ind = re.findall(r'inductive (\w+)[^\n]*\n((?:\s+\|[^\n]*\n)+)', txt)
    res[name] = dict(
        regions_left=re.findall(r'\.(reg|wordRun|finWord|gadget)\b', sL),
        regions_right=re.findall(r'\.(reg|wordRun|finWord|gadget)\b', sR),
        forbidden_factors=sorted(set(re.sub(r'\s', '', x) for x in re.findall(r'NoFactor\s*(\[[0-9, ]+\])', txt))),
        inductives={n: len(re.findall(r'^\s+\|', b, re.M)) for n, b in ind},
        words=sorted(set(re.sub(r'\s', '', w) for w in re.findall(r'\|\s*\.\w+\s*=>\s*(\[[0-9, ]*\])', txt))),
        nowhere_dense=('L' if 'IsNowhereDenseHalf ValidSeg segsL' in txt else '')
        + ('R' if 'IsNowhereDenseHalf ValidSeg segsR' in txt else ''),
        computable_step='def stepMacro' in txt)
json.dump(res, open(sys.argv[2], 'w'), indent=1)
