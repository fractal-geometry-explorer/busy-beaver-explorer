#!/bin/sh
# Fetch Ligocki's Quick_Sim at the pinned commit and check every source file
# against quicksim-Code.sha256. Installs its Python dependencies if missing.
# Usage: tools/tqs/fetch_quicksim.sh [dest-dir]   (default ~/.cache/tqs)
set -eu
COMMIT=6aa0e127adbf7a6d613d42eb91e2df3840a3191f
HERE=$(cd "$(dirname "$0")" && pwd)
DEST=${1:-$HOME/.cache/tqs}
DIR=$DEST/busy-beaver-$(echo $COMMIT | cut -c1-12)
TGZ=/mnt/project-files/tools/tqs/quicksim-$(echo $COMMIT | cut -c1-12)-Code.tgz
if [ ! -f "$DIR/Code/Quick_Sim.py" ]; then
  mkdir -p "$DIR"
  if [ -f "$TGZ" ]; then
    tar -xzf "$TGZ" -C "$DIR"
  else
    git -C "$DIR" init -q
    git -C "$DIR" fetch -q --depth 1 https://github.com/sligocki/busy-beaver.git $COMMIT
    git -C "$DIR" checkout -q FETCH_HEAD
  fi
fi
( cd "$DIR/Code" && sha256sum -c --quiet "$HERE/quicksim-Code.sha256" ) || { echo "Quick_Sim sources do not match the pinned hashes" >&2; exit 1; }
python3 -c "import gmpy2, google.protobuf, psutil" 2>/dev/null || python3 -m pip install -q 'gmpy2>=2.2' 'protobuf>=6.31' 'psutil>=7'
echo "$DIR/Code"
