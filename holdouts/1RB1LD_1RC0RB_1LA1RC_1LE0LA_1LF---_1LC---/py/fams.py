"""The step families of the walk that gen_fam.py proves: (name, suffix, header index, digit runs top to bottom).
One reading state: suffix 0001 with header 0110111.  The step reads (00)^k and then a pair: 01 goes on (to the
suffix 0000), 10 and 11 end the rebuild (suffix '', header 0110101)."""
FAMS = [
    ("step_0001h7_01", "0001", 1, "0:1,1:1"),
    ("step_0001h7_10", "0001", 1, "1:1,0:1"),
    ("step_0001h7_11", "0001", 1, "1:2"),
    ("step_0001h7_01z", "0001", 1, "0:1,1:1,0:2*r+2"),   # 0 1 (00)^(r+1)
    ("step_0001h7_10z", "0001", 1, "1:1,0:2*r+3"),       # 1 0 (00)^(r+1)
    ("step_0001h7_11z", "0001", 1, "1:2,0:2*r+2"),       # 1 1 (00)^(r+1)
]
