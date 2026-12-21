# ap.sh PATCH: git am -3; on conflict show unmerged files and conflict hunks of status.json files
P=/mnt/project-files/merge-train/incoming/$1.patch
git am -3 -q $P >/dev/null 2>&1 && { echo "CLEAN $1"; exit 0; }
echo "CONFLICT $1"; git status --short | grep -E '^(UU|AA|DU|UD|DD|AU|UA)'
python3 /home/user/mt/show.py $(git diff --name-only --diff-filter=U | grep status.json) 2>/dev/null | cut -c1-1200; exit 1
