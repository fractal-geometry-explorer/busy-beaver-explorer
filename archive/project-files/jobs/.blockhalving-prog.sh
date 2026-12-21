for j in /mnt/project-files/jobs/*blockhalving-100x /mnt/project-files/jobs/*halving-map-hunt; do g=$(ls -d $j/gen/*/ | tail -1); echo "$(basename $j | cut -c1-24): $(cat ${g}PROGRESS)"; done
