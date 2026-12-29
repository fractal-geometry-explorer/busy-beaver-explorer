"""bbchallenge's current list of BB(6) holdouts, in one place: change FILE and external.json's KEY when a new list arrives.

The list is busycoq's verify/BB6Holdouts.v (BB6 branch), kept up to date by its maintainer. Rocq proves there that
deciding every machine in the listed subtrees decides every six-state, two-symbol machine. A subtree is the listed
machine together with every machine obtained by filling some of its undefined transitions ("---").

A listed machine can go by another name than the one this repository uses: external.json's "listed_as" gives it.
"""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
FILE = "BB6_holdouts_448.txt"
KEY = "upstream_list_448"


def names():
    """The machines as the list writes them."""
    with open(os.path.join(HERE, FILE)) as f:
        return f.read().split()


COUNT = len(names())


def ours():
    """The machines on the list, under the names used here (the 608 names of October 2026)."""
    with open(os.path.join(HERE, "external.json")) as f:
        ms = json.load(f)["machines"]
    alias = {e["listed_as"]["name"]: m for m, e in ms.items() if "listed_as" in e}
    return {alias.get(n, n) for n in names()}
