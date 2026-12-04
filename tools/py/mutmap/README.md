# Mutation sensitivity map

Every single-transition variant of each open holdout, through cheap deciders. Report and results:
`holdouts/recent-proofs/followup/mutation-map.md`; page: `pages/holdouts/mutation-map.html`.

```
# the job (needs longrun.py next to it; registered as longrun job mutation-map-494)
gcc -O2 -o tcyc ../../c/tcyc.c && gcc -O2 -o bkr ../../c/bkr.c && gcc -O2 -o ngramcps ../../c/ngramcps.c
# plus mxdys's FAR main.exe (busycoq BB6 tooling) as ./main.exe, and machines.txt (one machine per line)
python3 mutmap.py                       # writes res.json into $LR_CKPT
# usage counts, analysis, page data
gcc -O2 -I../../c -o tuse ../../c/tuse.c
while read m; do echo "#$m"; ./tuse $m 100000000; done < machines.txt > tuse.txt
python3 analyze.py res.json tuse.txt BB6_holdouts_608.txt   # summary.json
python3 build_data.py res.json tuse.txt                     # mutation-map-data.json
```

Verdict codes in `res.json`: `H<steps>` halts; `N:tcyc`, `N:tcyc8` translated cycler (2·10⁶ or 10⁸ steps); `N:bkr`
backward reasoning; `N:ng<args>` n-gram CPS; `N:far<i>` line i of `far_actions.txt`; `O` open.
