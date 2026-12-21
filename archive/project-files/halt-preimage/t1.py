import islpy as isl, time, importlib.util
spec = importlib.util.spec_from_file_location('models','models.py'); mod=importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
M=mod.MODELS[0]
R=isl.Map(M['rel']).coalesce(); H=isl.Set(M['halt']); S0=isl.Set(M['start'])
print(R.is_single_valued(), R.n_basic_map())
B=H; Ri=R.reverse()
for k in range(1,12):
    t=time.time(); P=B.apply(Ri); B2=B.union(P).coalesce()
    print(k, B2.n_basic_set(), round(time.time()-t,2), B2.is_subset(B), flush=True)
    if k<=3: print('  ', B2)
    B=B2
