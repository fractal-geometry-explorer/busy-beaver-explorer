#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Events.lean HaltPred.lean No111.lean LongP2Rules.lean LongP2.lean ChainRules.lean Chain.lean Overflow.lean Engine.lean Cascade.lean CascadeFacts.lean RightFacts.lean ReType.lean ReTable.lean ReChain.lean Reset.lean Auto.lean Break.lean Ovf.lean Room.lean Reread.lean FarEnd.lean Push.lean Front.lean End.lean
