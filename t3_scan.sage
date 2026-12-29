# t3_scan.sage -- scan all classes (c_1,...,c_e) mod p, c_e != 0, for the general self-referential
# Algorithm II (t3_modp_automaton.sage):  sage t3_scan.sage d e p1,p2,... [levels]
# For each p: the classes surviving `levels` levels (default 1000), up to the symmetry x -> zeta x,
# zeta^{d-1} = 1 (Lemma zeta), and for each surviving class the result of the automaton method.
load('t3_modp_automaton.sage')
import sys, time
d=int(sys.argv[1]); e=int(sys.argv[2]); ps=[int(t) for t in sys.argv[3].split(',')]
levels=int(sys.argv[4]) if len(sys.argv)>4 else 1000
for p in ps:
    F=GF(p); t0=time.time()
    zetas=[z for z in F if z^(d-1)==1]
    surv=[]; longest=(0,None)
    for c in itertools.product(range(p),repeat=e):
        if c[-1]==0: continue
        fz=first_zero(F,d,list(c),levels//d+1)
        if fz is None: surv.append(c)
        elif fz>longest[0]: longest=(fz,c)
    print("d=%d e=%d p=%d: %d surviving classes (%d levels); longest dying class %s dies at v_%d  [%.0fs]"
          %(d,e,p,len(surv),levels,str(longest[1]),longest[0],time.time()-t0))
    done=set()
    for c in surv:
        if c in done: continue
        orb=sorted(set(tuple(ZZ(F(c[j])*z^(j+1)) for j in range(e)) for z in zetas)); done.update(orb)
        st,res=try_prove(F,d,list(c),maxblocks=(10^6 if d<=9 else 400000))
        extra=""
        if res is not None:
            nl,ns,fu=info(F,d,list(c),*res); extra=" letters=%d states(s_n)=%d state_fn_of_letters=%s"%(nl,ns,fu)
        print("   orbit",orb,":",st+extra)
    sys.stdout.flush()
