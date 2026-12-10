"""Tests of tools/py/evmodel.py, the event-model generator.

Always: the reference table (the block model of 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---) regenerates
ModelRules.lean byte for byte and the model part of ModelRun.lean (from `## Events` to `## Termination`, and the
statement of `ev_total`) byte for byte; a wrong block rule, a wrong glue rule and a wrong nested call are each caught
by the Python checks before any Lean is written.  With LEAN set (scripts/setup-lean.sh), the whole generated model
file, fuel skeleton included, is also compiled.

usage: [LEAN=... LEANLIB=...] python3 tools/tests/test_evmodel.py
"""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
GEN = os.path.join(ROOT, 'tools', 'py', 'evmodel.py')
REF = os.path.join(ROOT, 'holdouts', '1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---', 'lean')
SPEC = os.path.join(REF, 'model_spec.py')


def run(*args):
    return subprocess.run([sys.executable, GEN] + list(args), capture_output=True, text=True)


class EvModel(unittest.TestCase):
    def test_reference_regenerates(self):
        p = run(SPEC, '--check', '--trials', '100')
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertIn('ModelRules.lean: same', p.stderr)
        self.assertIn('ModelRun.lean: same', p.stderr)
        self.assertIn('ev_total statement: same', p.stderr)

    def test_wrong_rules_caught(self):
        src = open(SPEC).read()
        for old, new in [("ex('D', 3, [1, 1, 1, 'l'])", "ex('D', 3, [1, 1, 'l'])"),       # a block rule
                         ("Glue('A1', 'A', 1, ex('A', 2))", "Glue('A1', 'A', 1, ex('C', 2))"),  # a glue rule
                         ("'B', 'hd', [2, 1]", "'B', 'hd', [2, 2]")]:                      # a nested call
            self.assertIn(old, src)
            d = tempfile.mkdtemp()
            try:
                open(os.path.join(d, 'model_spec.py'), 'w').write(src.replace(old, new))
                p = run(os.path.join(d, 'model_spec.py'), '--out', d, '--model-only', '--trials', '100')
                self.assertNotEqual(p.returncode, 0, old)
                self.assertIn('AssertionError', p.stderr)
                self.assertFalse(os.path.exists(os.path.join(d, 'ModelRun.lean')))
            finally:
                shutil.rmtree(d)

    @unittest.skipUnless(os.environ.get('LEAN'), 'LEAN not set')
    def test_generated_file_compiles(self):
        d = tempfile.mkdtemp()
        try:
            files = ['Machine.lean', 'Blank.lean', 'Rules.lean', 'TailRules.lean', 'Phase.lean', 'TailPhase.lean',
                     'Map.lean']
            for f in files:
                shutil.copy(os.path.join(REF, f), d)
            p = run(SPEC, '--out', d, '--trials', '50')
            self.assertEqual(p.returncode, 0, p.stderr)
            c = subprocess.run([os.path.join(ROOT, 'tools', 'lean', 'check.sh'), d] + files
                               + ['ModelRules.lean', 'ModelRun.lean'], capture_output=True, text=True)
            self.assertEqual(c.returncode, 0, c.stdout + c.stderr)
            self.assertIn('ALL CHECKED', c.stdout)
        finally:
            shutil.rmtree(d)


if __name__ == '__main__':
    unittest.main()
