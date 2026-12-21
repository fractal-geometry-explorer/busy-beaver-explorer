import os, sys, threading
sys.setrecursionlimit(1000000)
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__))))
def main():
    import lsa_phase
    R, frames, nph = lsa_phase.load_state(os.path.join(os.environ['LR_CKPT'], 'ck.pkl'))
    assert nph > 0 and len(frames) == nph, 'bad state'
    print('ck.pkl ok: phase %d, %d frames' % (nph, len(frames)))
    os._exit(0)
threading.stack_size(1024 << 20)
t = threading.Thread(target=main); t.start(); t.join(); os._exit(1)
