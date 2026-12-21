#!/bin/bash
set -- $1
r=$(timeout 60 ./rwlcps $1 $2 $3 $4 $5 $5 400000 2>/dev/null | tail -1)
echo "$1 L$2 T$3 M$4 K$5 : ${r:-TIMEOUT}"
