export MORPH_SNAPS=/home/user/w/snaps
for m in $(cat cand.txt); do [ -e out/$m.json ] || echo $m; done | xargs -P4 -I{} sh -c 'timeout 900 python3 wide.py {} > out/{}.tmp 2>out/{}.err; mv out/{}.tmp out/{}.json'
