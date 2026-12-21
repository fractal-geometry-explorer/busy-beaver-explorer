# summary of the late-cycler sweep jobs: progress and any non-RUN result
J="t00 t01 t02 t03 t04 t05b t06 t07 t08 t09 t10 t11 t12 t13 t14 t15 big"
newest() { m=$(ls /mnt/project-files/jobs/holdouts-late-cycler-sweep-$1/gen/*/MANIFEST.json 2>/dev/null | sort | tail -1); [ -n "$m" ] && dirname $m; }
for s in $J; do g=$(newest $s); echo "$s $( [ -n "$g" ] && cat $g/PROGRESS)"; done
for s in $J; do g=$(newest $s); [ -n "$g" ] && cat $g/results.tsv; done | awk -F'\t' '$3!="RUN"' | cut -f1-4,11-12
