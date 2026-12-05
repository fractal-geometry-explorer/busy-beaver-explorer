#!/bin/sh
# Derive TCD1.v from busycoq's verify/PR_TranslatedCounter.v (BB6 branch, tested at 69c20cb):
# the file up to count_maxQ (cut before `Lemma inv_m2`), with `dtop` widened to include counters whose top digit
# is D1, and the one destruct pattern that needs a third case. Run inside busycoq's verify/ folder.
set -e
SRC=PR_TranslatedCounter.v
L=$(grep -n "^Lemma inv_m2" $SRC | cut -d: -f1)
head -n $((L-1)) $SRC > TCD1.v
echo "End Gen." >> TCD1.v
sed -i 's/^Definition dtop tp := tp = TDig D2 \\\/ tp = TLone\.$/Definition dtop tp := tp = TDig D2 \\\/ tp = TLone \\\/ tp = TDig D1./' TCD1.v
sed -i 's/destruct Hdt as \[-> | ->\]; unfold topok; auto/destruct Hdt as [-> | [-> | ->]]; unfold topok; auto/' TCD1.v
grep -q "^Definition dtop tp := tp = TDig D2 \\\\/ tp = TLone \\\\/ tp = TDig D1\.$" TCD1.v || { echo "mkTCD1: dtop not widened" >&2; exit 1; }
[ "$(grep -c 'destruct Hdt as \[-> | \[-> | ->\]\]; unfold topok; auto' TCD1.v)" = 3 ] || { echo "mkTCD1: expected 3 patched destructs" >&2; exit 1; }
