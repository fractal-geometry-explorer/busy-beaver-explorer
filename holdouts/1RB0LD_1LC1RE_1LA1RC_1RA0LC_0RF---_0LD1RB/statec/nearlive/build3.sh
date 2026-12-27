#!/bin/bash
set -e
if [ ! -f /usr/include/gmpxx.h ]; then
  (apt-get install -y libgmp-dev >/dev/null 2>&1) || (apt-get update >/dev/null 2>&1 && apt-get install -y libgmp-dev >/dev/null 2>&1)
fi
g++ -O2 -DSPARSE -o nl3 nl3.cpp -lgmpxx -lgmp
