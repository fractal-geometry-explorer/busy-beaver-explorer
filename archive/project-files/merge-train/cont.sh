for d in $(git diff --name-only --diff-filter=U | grep status.json | awk -F/ '{print $2}'); do python3 holdouts/build_pages.py $d >/dev/null 2>&1; done
git add -A holdouts pages && GIT_EDITOR=true git am --continue 2>&1 | tail -1; git status --short | grep '^UU'; git log --oneline -1 | cat
