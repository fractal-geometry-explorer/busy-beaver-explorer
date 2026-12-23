MACHINE = "1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---"
DIR = "holdouts/1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/lean"
IMPORTS = ['Round']
THEOREM = 'Round.lean: next_sound on token words (the round map)'
START = '[H130046.Tok.V, H130046.Tok.K, H130046.Tok.Q]'
STATE = 'List H130046.Tok'
ALTS = ['H130046.Tok.V', 'H130046.Tok.K', 'H130046.Tok.Q']
LEAN = r"""
open H130046

def fzCfg (s : List H130046.Tok) : Config := rcfg (cellsW s)
def fzNext (s : List H130046.Tok) : Fz.ResT (List H130046.Tok) := match next s with | some t => .ok t | none => .out
def fzDom (s : List H130046.Tok) : Bool := true
"""
ORBIT_KMAX = 8  # a word triples in length every round: round 7 is past 10^9 steps
SEEDS = ["[H130046.Tok.V, H130046.Tok.K, H130046.Tok.Q]", "[H130046.Tok.V, H130046.Tok.Q, H130046.Tok.K, H130046.Tok.Q]", "[H130046.Tok.V, H130046.Tok.V, H130046.Tok.K, H130046.Tok.K, H130046.Tok.Q, H130046.Tok.Q]"]
SEED_MAXLEN = 500
