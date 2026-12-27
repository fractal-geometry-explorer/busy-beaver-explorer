"""smtinv: inductive invariants (linear inequalities + residues) for counter programs, by Z3. See README.md."""
from .prog import Prog, from_system, from_chc
from .engine import Engine, Inv, check, dir_str
from .synth import synthesize, harvest, Result
