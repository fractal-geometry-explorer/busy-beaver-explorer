import sys
sys.path.insert(0,'.')
from rlang import RLang
from fix import run
from zparse import zparse
fr=open('fronts_out.txt').read().split('\n') if False else None
