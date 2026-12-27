"""The digit model of 1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA: an exact simulator at sample points.

Up to renaming the states (A B C D E F -> E C D F A B), this table differs from that of
1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC--- only in the direction of D0 (0LB here, 0RB would be the other machine).
The tape at a sample point (B on a 0 at the right end) has the same digits, so the code of that machine's
`py/digits.py` is used with this table.  Every window is still run symbolically on this machine.

usage: python3 digits.py check STEPS                compare with a direct run from blank tape up to STEPS
       python3 digits.py far STEPS SWEEPS [EVERY]    from the last sample before STEPS, SWEEPS sweeps more
"""
import importlib.util
import os

M = "1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA"
TWIN = "1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---"
PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", TWIN, "py", "digits.py")
_s = importlib.util.spec_from_file_location("twin_digits", PATH)
twin = importlib.util.module_from_spec(_s)
_s.loader.exec_module(twin)
SPEC = twin.Spec(M, (1, 2), dict(twin.SPEC.shapes), "101", "B", 0)
if __name__ == "__main__":
    twin.main(SPEC, ("S3",))
