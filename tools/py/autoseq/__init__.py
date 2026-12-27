"""A decision procedure for first-order claims about k-automatic sequences.  See README.md."""
from .dfa import DFA
from .seq import AutSeq, kernel_profile
from .formula import Checker, parse, ParseError
from .runs import max_run, factors, occurs
from . import library

__all__ = ["DFA", "AutSeq", "kernel_profile", "Checker", "parse", "ParseError", "max_run", "factors", "occurs", "library"]
