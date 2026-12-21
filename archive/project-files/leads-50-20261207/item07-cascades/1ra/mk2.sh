# mk.sh FAM NARGS NAME STMT NEXTRA SEDEXPR OUT
cd /home/user/bbe/holdouts/1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---/lean
(echo "import RowsBase"; echo "set_option linter.unusedSimpArgs false"; echo "set_option maxHeartbeats 0"; echo "namespace H65140"; echo "open TM"; echo;
python3 py/gen_rows2.py $1 $2 $3 <(sed "$6" py/st/$4.txt) $5 $8; echo; echo "end H65140") > $7
