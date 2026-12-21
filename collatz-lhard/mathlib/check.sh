#!/bin/bash
# Build the Mathlib part of the formalization and print the axioms of its main theorems.
# Needs elan (or the toolchain in lean-toolchain) and network access to cache.mathlib.org for the prebuilt Mathlib.
set -e
cd "$(dirname "$0")"
lake exe cache get
lake build
out="$(lake env lean CollatzLHard/Axioms.lean)"
echo "$out"
if echo "$out" | grep -q "sorryAx\|ofReduceBool"; then echo "unexpected axiom"; exit 1; fi
echo "ALL CHECKED"
