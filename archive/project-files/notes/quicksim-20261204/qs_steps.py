# Run Ligocki's Quick_Sim (path in QS_CODE) and also print the step count at each progress print.
import sys, os, math, runpy
code = os.environ['QS_CODE']
sys.path.insert(0, code)
sys.set_int_max_str_digits(0)
from Macro import Simulator
orig = Simulator.Simulator.print_self
def ps(self, *a, **k):
    orig(self, *a, **k)
    n = self.step_num
    try:
        v = int(n); print('STEPS_LOG10 %.3f' % math.log10(max(v, 1)), 'loops', self.total_loops, flush=True)
    except Exception as e:
        print('STEPS_EXPR', str(n)[:200], flush=True)
Simulator.Simulator.print_self = ps
sys.argv = [code + '/Quick_Sim.py'] + sys.argv[1:]
runpy.run_path(code + '/Quick_Sim.py', run_name='__main__')
