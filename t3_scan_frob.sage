# t3_scan_frob.sage -- the Frobenius case d = p (t3_modp.tex, Section "d = p"):  sage t3_scan_frob.sage d e
# Over F_p with d = p, J = prod P(x^{p^t}) satisfies P J^{p-1} = 1.  For every class mod p with c_e != 0
# that survives 1000 levels: the automaton proof (Proposition verif), the number of states, and the
# eventual periods of the letters and of the states, PROVED on the automaton (prove_period).
load('t3_modp_automaton.sage')
import sys
d=int(sys.argv[1]); e=int(sys.argv[2]); p=d; F=GF(p)
zetas=[z for z in F if z^(d-1)==1]
surv=[c for c in itertools.product(range(p),repeat=e) if c[-1]!=0 and first_zero(F,d,list(c),1000//d+1) is None]
print("d=p=%d e=%d: %d classes survive 1000 levels"%(d,e,len(surv)))
done=set()
for c in surv:
    if c in done: continue
    orb=sorted(set(tuple(ZZ(F(c[j])*z^(j+1)) for j in range(e)) for z in zetas)); done.update(orb)
    for cc in orb:
        st,res=try_prove(F,d,list(cc),maxblocks=2*10^6,Ms=(5,8,16,32))
        line="   %s : %s"%(cc,st)
        if res is not None:
            nl,ns,fu=info(F,d,list(cc),*res)
            per=letter_period(F,d,*res)
            line+="; letters %d, states %d"%(nl,ns)
            if per is not None:
                (m0,lL),(t0,lB),sp=per
                line+="; L(m+%d)=L(m) for m>=%d [proved]"%(lL,m0)
                line+="; s_n periodic: %s"%("period %d from block %d [proved]"%(sp[1],sp[0]) if sp else "no")
                S=res[1]; line+="; L(1..%d) = %s"%(m0+lL-1,[tuple(int(a) for a in l) for l in letters_of(F,S)[:m0+lL-1]])
            else: line+="; letters not eventually periodic (in the data)"
        print(line); sys.stdout.flush()
