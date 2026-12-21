#!/bin/bash
# usage: pipe.sh DIR K CAP MODR BIGT  (my and anc built in ..)
set -e
D=$1; K=$2; C=$3; M=$4; B=$5
cd $D
cp ../my . 
FARLOG=log.txt FARLOGN=40000000 ./my $K $C 400000000 1 $M $B | head -1
../anc log.txt ancestors.txt
ONLYREAL=1 REAL=100000000 ./my $K $C 1 1 $M $B
python3 /home/user/work/realdfa.py $K $C $M $B 1e7 realk.txt
cat realc.txt >> realk.txt
cp ../front.py ../first.py . 2>/dev/null || true
python3 front.py 10 | cut -c1-260
