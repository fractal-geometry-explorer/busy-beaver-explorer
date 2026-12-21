import os, importlib.util
HERE=os.path.dirname(os.path.abspath(__file__))
def load(which):
    path=os.path.join(HERE,'digits_%s.py'%which)
    spec=importlib.util.spec_from_file_location('digits_'+which, path)
    DG=importlib.util.module_from_spec(spec); spec.loader.exec_module(DG)
    S=DG.SPEC
    if which=='m1' and 'U' not in S.shapes:
        S.shapes['U']=[(2,3)]; S.shapes['V']=[(3,1)]
        S.order=sorted(S.shapes.items(), key=lambda kv:-len(kv[1]))
    return DG,S
