"""Generate lean/ModelRules.lean: the block rules of the model run (lean/ModelRun.lean), each proved by
tools/deepmind/dmproof.py.  The rules are the table in model_spec.py, read by tools/py/evmodel.py, which also writes
the model part of ModelRun.lean (`--check` compares both with the files here).
Run from anywhere: python3 holdouts/<machine>/lean/modelrules.py"""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..', '..', '..')
sys.exit(subprocess.call([sys.executable, os.path.join(ROOT, 'tools', 'py', 'evmodel.py'),
                          os.path.join(HERE, 'model_spec.py'), '--rules-only'] + sys.argv[1:]))
