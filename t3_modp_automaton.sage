# t3_modp_automaton.sage -- automaton proofs that the self-referential general Algorithm II
# (deg P = e arbitrary, also e >= d; README.md "Block recurrence", f1algo.sage) never produces v = 0,
# for J = prod_t P(x^{d^t}), P = 1 + c_1 x + ... + c_e x^e, over a field F (GF(p) or a number field).
#
# Block map with a state.  Letters L(m) = (u_m, v_{m-1}).  State s_n = (alpha_n, tau_n, G0_n, G1_n),
# polynomials in F[x], where (G0_n, G1_n) = x^{2d} g_n.  Block n >= 0:
#     BL(n) = (L(dn+1), ..., L(dn+d); s_{n+1}) = Phi( L(n+1), s_n ),
# s_0 = (1, 0, 0, P x^2).  Self-referential: L(n+1) = component (n mod d) of BL(floor(n/d)),
# and for n = 0: L(1) = (-c_1, 1) (ubar_1 = u_1 = -c_1, vbar_0 = v_0 = 1).
# The sequence s'(0) = (*, ..., *; s_0), s'(t) = BL(t-1) (t >= 1) satisfies, for t >= 0, 0 <= r < d,
#     s'(dt+r+1) = Phi( component r of s'(t+1), state of s'(dt+r) ),
# which is verified on a guessed d-automaton for s' (Proposition verif of t3_modp.tex).
#
# Usage:  sage t3_modp_automaton.sage test                  (compare with f1algo.sage over QQ, GF(p))
#         sage t3_modp_automaton.sage d p c1,...,ce          (one class mod p)
import sys, itertools

def make_P(F,c):
    R=PolynomialRing(F,'x'); x=R.gen()
    return R, 1+sum(F(cj)*x^(j+1) for j,cj in enumerate(c))

def _div_x2(f):
    """exact division by x^2 (raises if not exact)"""
    if f[0]!=0 or f[1]!=0: raise ArithmeticError("not divisible by x^2")
    return f.shift(-2)

def Phi(R,d,Lin,st):
    """block map.  Lin = (ubar_{n+1}, vbar_n), st = (alpha_n, tau_n, G0_n, G1_n).
       Returns (letters L(dn+1..dn+d), new state) or None if some v of the block vanishes."""
    x=R.gen(); ub,vb=Lin; alpha,tau,G0,G1=st
    m=1+ub*x^d
    X=m*alpha-vb*G0
    Z0=-_div_x2(m*x^2*tau-vb*G1)
    v0=Z0[0]
    if v0==0: return None
    W=[X,Z0/v0]; us=[]; vs=[v0]
    for j in range(1,d):
        uj=W[j-1][1]-W[j][1]; vj=W[j][2]+uj*W[j][1]-W[j-1][2]
        us.append(uj)
        if vj==0: return None
        vs.append(vj)
        W.append(_div_x2((1+uj*x)*W[j]-W[j-1])/vj)
    a1=W[d]; ud=W[d-1][1]-a1[1]; us.append(ud)
    t1=_div_x2(W[d-1]-(1+ud*x)*a1)
    # new G = x^{2d} T_n^{-1} (alpha_n, x^2 tau_n),  M_j^{-1}(p,q) = (q/a_j, p - b_j q/a_j), a_j = -v_{j-1} x^2
    w0=x^(2*d)*alpha; w1=x^(2*d+2)*tau
    for j in range(d):
        qa=-_div_x2(w1)/vs[j]
        w0,w1=qa,w0-(1+us[j]*x)*qa
    letters=tuple((us[j],vs[j]) for j in range(d))
    return letters,(a1,t1,w0,w1)

def state0(R,P):
    x=R.gen(); return (R(1),R(0),R(0),P*x^2)

# Values of s' are stored ENCODED (hashable, compact): letters as tuples of field elements, state as
# tuples of coefficient tuples; over a prime field GF(p) all field elements are stored as Python ints.
def _enc_el(F):
    return (lambda a: int(a)) if (F.is_finite() and F.is_prime_field()) else (lambda a: a)

def enc(F,b):
    e=_enc_el(F); lets,st=b
    L=None if lets is None else tuple((e(u),e(v)) for (u,v) in lets)
    return (L, tuple(tuple(e(a) for a in f.list()) for f in st))

def dec_letter(F,l): return (F(l[0]),F(l[1]))

def dec_state(F,R,st): return tuple(R([F(a) for a in f]) for f in st)

def gen(F,d,c,nblocks):
    """encoded s'(0..nblocks): s'(0) = (None, s_0), s'(t) = BL(t-1).  None if some v vanishes."""
    R,P=make_P(F,c)
    st=state0(R,P)
    S=[enc(F,(None,st))]
    L1=(-F(c[0]),F(1))
    b=Phi(R,d,L1,st)
    if b is None or b[0][0]!=L1: return None
    S.append(enc(F,b)); st=b[1]
    for n in range(1,nblocks):
        lam=dec_letter(F,S[n//d+1][0][n%d])
        b=Phi(R,d,lam,st)
        if b is None: return None
        S.append(enc(F,b)); st=b[1]
    return S

def first_zero(F,d,c,nblocks):
    """index m of the first vanishing v_m (None if none in the first nblocks blocks)"""
    R,P=make_P(F,c)
    S=[(None,state0(R,P))]
    for n in range(nblocks):
        lam=(-F(c[0]),F(1)) if n==0 else S[n//d+1][0][n%d]
        b=_Phi_first_zero(R,d,lam,S[n][1])
        if isinstance(b,(int,Integer)): return d*n+b
        if n==0 and b[0][0]!=lam: raise ValueError("initial letter")
        S.append(b)
    return None

def _Phi_first_zero(R,d,Lin,st):
    """as Phi, but returns j if v_{dn+j} is the first vanishing v of the block"""
    x=R.gen(); ub,vb=Lin; alpha,tau,G0,G1=st
    m=1+ub*x^d; X=m*alpha-vb*G0; Z0=-_div_x2(m*x^2*tau-vb*G1)
    if Z0[0]==0: return 0
    W=[X,Z0/Z0[0]]
    for j in range(1,d):
        uj=W[j-1][1]-W[j][1]; vj=W[j][2]+uj*W[j][1]-W[j-1][2]
        if vj==0: return j
        W.append(_div_x2((1+uj*x)*W[j]-W[j-1])/vj)
    return Phi(R,d,Lin,st)

def letters_of(F,S):
    """L(1), L(2), ... from (encoded) s'"""
    return [dec_letter(F,l) for b in S[1:] for l in b[0]]

# ---------- automata (least significant digit first) ----------
def guess(S,d,M):
    N=len(S); states=[(1,0)]; key={}; delta=[]
    def pre(a,r):
        if a*(M-1)+r>=N: return None
        return tuple(S[a*n+r] for n in range(M))
    key[pre(1,0)]=0; i=0
    while i<len(states):
        a,r=states[i]; row=[]
        for dig in range(d):
            ch=(a*d,r+dig*a); pf=pre(*ch)
            if pf is None: return None
            if pf not in key: key[pf]=len(states); states.append(ch)
            row.append(key[pf])
        delta.append(row); i+=1
    return delta,[S[r] for (a,r) in states]

def evalA(delta,out,q,n,d):
    while n: q=delta[q][n%d]; n//=d
    return out[q]

def prove(F,d,c,delta,out):
    """hypotheses of Proposition verif (t3_modp.tex)"""
    R,P=make_P(F,c)
    for q in range(len(delta)):
        if out[delta[q][0]]!=out[q]: return "leading-zero inconsistency"
    q0=0
    if out[q0]!=enc(F,(None,state0(R,P))): return "initial value s'(0)"
    s1=evalA(delta,out,q0,1,d)
    if s1[0] is None or dec_letter(F,s1[0][0])!=(-F(c[0]),F(1)): return "first letter"
    tau=tuple([(delta[q0][r],0) for r in range(d)]+[(delta[q0][0],1)]+[(q0,1)])
    seen={tau}; stack=[tau]
    while stack:
        t=stack.pop()
        vals=[evalA(delta,out,q,a,d) for (q,a) in t]
        lam=vals[d+1]
        if lam[0] is None: return "dummy letter used"
        for r in range(d):
            b=Phi(R,d,dec_letter(F,lam[0][r]),dec_state(F,R,vals[r][1]))
            if b is None: return "a v vanishes (recurrence undefined)"
            if enc(F,b)!=vals[r+1]: return "recurrence fails"
        for r in range(d):
            nt=tuple((delta[q][(r+a)%d],(r+a)//d) for (q,a) in t)
            if nt not in seen: seen.add(nt); stack.append(nt)
    return "PROVED (%d states, %d tuples)"%(len(delta),len(seen))

def try_prove(F,d,c,nblocks=None,Ms=(8,16,32,64),maxblocks=400000):
    """guess an automaton from the first nblocks blocks (default: d^k >= 40000), and prove it;
       if the data are not enough, retry with d times more blocks, up to maxblocks"""
    if nblocks is None: nblocks=d^ceil(log(40000,d))
    first=True
    while True:
        S=gen(F,d,c,nblocks)
        if S is None: return "a v vanishes before block %d"%nblocks, None
        st="no automaton found"
        for M in Ms:
            g=guess(S,d,M)
            if g is None: st="not enough data (M=%d, %d blocks)"%(M,nblocks); break
            st=prove(F,d,c,*g)
            if st.startswith("PROVED"): return st, (g, S)
        if st.startswith("not enough") and first:      # fallback: eventually periodic s'
            pp=find_period_full(S)
            if pp is not None:
                g=periodic_automaton(S,d,*pp); st2=prove(F,d,c,*g)
                if st2.startswith("PROVED"):
                    return st2+" [periodic automaton: s'(t+%d) = s'(t) for t >= %d]"%(pp[1],pp[0]), (g,S)
        if not st.startswith("not enough") or d*nblocks>maxblocks: return st, None
        nblocks*=d; first=False

def periodic_automaton(S,d,t0,l):
    """the d-automaton (lsd first, satisfying (lz)) of the sequence s with s(n) = S[n] for n < t0 + l and
       s(n + l) = s(n) for n >= t0.  States: ('e', k, a) = exact value a < d^k read so far (while d^k <= t0),
       then ('x', D, a) (a < t0 exact, D = d^k mod l) and ('c', D, a mod l) (a >= t0)."""
    def rep(cl):      # representative n >= t0 of the class cl mod l
        return t0+((cl-t0)%l)
    idx={}; states=[]; delta=[]; out=[]
    def get(st):
        if st not in idx:
            idx[st]=len(states); states.append(st)
        return idx[st]
    get(('e',0,0)); i=0
    while i<len(states):
        st=states[i]; row=[]
        for r in range(d):
            if st[0]=='e':
                k,a=st[1],st[2]; na=a+r*d^k
                if d^(k+1)<=t0: ns=('e',k+1,na)
                elif na<t0: ns=('x',d^(k+1)%l,na)
                else: ns=('c',d^(k+1)%l,na%l)
            else:
                D,a=st[1],st[2]
                if st[0]=='x' and r==0: ns=('x',D*d%l,a)
                else: ns=('c',D*d%l,(a+r*D)%l)
            row.append(get(ns))
        delta.append(row); i+=1
    for st in states:
        a=st[2]
        out.append(S[a] if st[0] in ('e','x') else S[rep(a)])
    return delta,out

def find_period_full(S,t_min=1):
    """(t0, l): smallest period of the full sequence s' on the second half of the data, with its start"""
    N=len(S)
    for l in range(1,N//4):
        if all(S[t]==S[t+l] for t in range(N//2,N-l)):
            t0=N//2
            while t0>t_min and S[t0-1]==S[t0-1+l]: t0-=1
            return t0,l
    return None

def try_prove_periodic(F,d,c,nblocks):
    """if s' looks eventually periodic, build its automaton directly and prove it (Proposition verif)"""
    S=gen(F,d,c,nblocks)
    if S is None: return "a v vanishes before block %d"%nblocks, None
    pp=find_period_full(S)
    if pp is None: return "s' not eventually periodic in the data", None
    t0,l=pp
    g=periodic_automaton(S,d,t0,l)
    st=prove(F,d,c,*g)
    return st+" [periodic automaton: s'(t+%d) = s'(t) for t >= %d]"%(l,t0), ((g,S) if st.startswith("PROVED") else None)

def find_period(S,part=0,t_min=1):
    """smallest (t0, l) with S[t][part] = S[t+l][part] for t0 <= t on the data (heuristic, l <= len/4)"""
    N=len(S)
    for l in range(1,N//4):
        if all(S[t][part]==S[t+l][part] for t in range(N//2,N-l)):
            t0=N//2
            while t0>t_min and S[t0-1][part]==S[t0-1+l][part]: t0-=1
            return t0,l
    return None

def prove_period(delta,out,d,t0,l,part=0):
    """PROOF (closure, eq. (closure)) that s(t+t0)[part] = s(t+t0+l)[part] for all t >= 0"""
    tau=((0,t0),(0,t0+l)); seen={tau}; stack=[tau]
    while stack:
        t=stack.pop()
        a,b=[evalA(delta,out,q,o,d)[part] for (q,o) in t]
        if a!=b: return False
        for r in range(d):
            nt=tuple((delta[q][(r+o)%d],(r+o)//d) for (q,o) in t)
            if nt not in seen: seen.add(nt); stack.append(nt)
    return True

def letter_period(F,d,g,S):
    """eventual period of the letters L(m) and of the full s' (blocks with states), both PROVED on the
       automaton; returns ((m0, lL), (t0, lB), (t0s, ls)) or None.  m0, lL: L(m+lL) = L(m) for m >= m0."""
    delta,out=g
    pb=find_period(S,0); ps=find_period(S,1)
    if pb is None: return None
    t0,lB=pb
    if not prove_period(delta,out,d,t0,lB,0): return None
    L=letters_of(F,S)
    m0=d*(t0-1)+1          # L(m+d lB) = L(m) for m >= m0  (proved)
    for lL in range(1,d*lB+1):
        if (d*lB)%lL: continue
        if all(L[m-1]==L[m-1+lL] for m in range(m0,m0+d*lB)):
            while m0>1 and L[m0-2]==L[m0-2+lL]: m0-=1
            break
    sp=None
    if ps is not None and prove_period(delta,out,d,ps[0],ps[1],1): sp=ps
    return (m0,lL),(t0,lB),sp

def info(F,d,c,g,S):
    """number of distinct letters, of distinct states, and whether the state sequence alone is automatic"""
    delta,out=g
    lets=set(l for o in out if o[0] is not None for l in o[0])
    sts=set(o[1] for o in out)
    # is the state a function of the letters of the same block?
    f={}
    for o in out:
        if o[0] is not None: f.setdefault(o[0],set()).add(o[1])
    func=all(len(v)==1 for v in f.values())
    return len(lets),len(sts),func

if sys.argv and sys.argv[0].endswith("t3_modp_automaton.sage") and len(sys.argv)>=2:
    if sys.argv[1]=="test":
        load('f1algo.sage')
        set_random_seed(2)
        for (d,e) in [(2,1),(2,2),(2,3),(3,3),(3,4),(4,4),(4,6),(5,7)]:
            for F in [QQ,GF(101)]:
                c=[F.random_element() for _ in range(e)]
                while c[-1]==0 or c[0]==0: c=[F.random_element() for _ in range(e)]
                nb=30 if F is QQ else 200
                S=gen(F,d,c,nb)
                out=algoII(F,d,c,d*nb)
                if S is None or out[0] is None: print((d,e),F,"zero v:",S is None,out[0] is None); continue
                u,v,_,_=out
                L=letters_of(F,S)
                ok=all(L[m-1]==(u[m],v[m-1]) for m in range(1,min(len(L),len(u))))
                print((d,e),F,"agree with f1algo up to L(%d):"%min(len(L),len(u)-1),ok)
    elif sys.argv[1]=="crosscheck":
        # index of the first vanishing v: block map vs Stieltjes' algorithm on the power series (f1algo)
        load('f1algo.sage')
        bad=0; n=0
        for (d,e,p) in [(2,2,13),(2,2,23),(2,2,31),(2,3,7),(3,3,7)]:
            F=GF(p)
            for c in itertools.product(range(p),repeat=e):
                if c[-1]==0: continue
                fz=first_zero(F,d,list(c),300); _,_,st=jfrac_direct(F,d,list(c),d*300); n+=1
                if fz!=st: bad+=1; print("DIFFERENCE",(d,e,p),c,fz,st)
        print(n,"classes compared (first vanishing v, up to level 600-900): differences",bad)
        F=GF(97); fz=first_zero(F,2,[0,16],5000); _,_,st=jfrac_direct(F,2,[0,16],fz+5)
        print("d=2 (0,16) mod 97: block map first zero v_%s, direct v_%s"%(fz,st))
        F=GF(3); c=[1,2,1,1,2]; L=letters_of(F,gen(F,3,c,1000)); u,v,st=jfrac_direct(F,3,c,2999)
        print("d=3",c,"mod 3: 2999 letters equal to the direct J-fraction:",st is None and all(L[m-1]==(u[m],v[m-1]) for m in range(1,3000)))
    elif len(sys.argv)>=4:
        d=int(sys.argv[1]); p=int(sys.argv[2]); F=GF(p)
        c=[int(t) for t in sys.argv[3].split(',')]
        print(c, try_prove(F,d,c)[0])
