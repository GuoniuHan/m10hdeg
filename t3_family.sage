# t3_family.sage -- characteristic 0 (task 3, goal 3).
#   sage t3_family.sage census d e B NBLK    : polynomials P = 1 + c_1 x + ... + c_e x^e over the fields
#        Q, Q(i), Q(zeta3), Q(sqrt2), Q(sqrt-2), Q(sqrt3), Q(sqrt5), Q(sqrt-7), Q(zeta8), with
#        c_j = a + b*theta, |a|,|b| <= B (Q(zeta8): coefficients 0, +-1, +-theta^k), c_e != 0;
#        for each, the letters of the first NBLK blocks: a candidate for an automatic J-fraction
#        has few distinct letters (we print those with <= 24 distinct letters among the first NBLK*d).
#   sage t3_family.sage prove d field c1;c2;...  : Proposition verif over the number field.
load('t3_modp_automaton.sage')
import sys, itertools

def fields():
    t=QQ['t'].gen()
    return [("Q",QQ,QQ(1)), ("Q(i)",)+(lambda K:(K,K.gen()))(NumberField(t^2+1,'i')),
            ("Q(zeta3)",)+(lambda K:(K,K.gen()))(NumberField(t^2+t+1,'w')),
            ("Q(sqrt2)",)+(lambda K:(K,K.gen()))(NumberField(t^2-2,'s')),
            ("Q(sqrt-2)",)+(lambda K:(K,K.gen()))(NumberField(t^2+2,'s')),
            ("Q(sqrt3)",)+(lambda K:(K,K.gen()))(NumberField(t^2-3,'s')),
            ("Q(phi)",)+(lambda K:(K,K.gen()))(NumberField(t^2-t-1,'f')),
            ("Q(sqrt-7)",)+(lambda K:(K,K.gen()))(NumberField(t^2-t+2,'s'))]

def count_letters(K,d,c,nblk,cap=24):
    """number of distinct letters in the first nblk blocks (stops at cap+1); None if a v vanishes"""
    R,P=make_P(K,c)
    S=[(None,state0(R,P))]; seen=set()
    for n in range(nblk):
        lam=(-K(c[0]),K(1)) if n==0 else S[n//d+1][0][n%d]
        b=Phi(R,d,lam,S[n][1])
        if b is None: return None
        S.append(b); seen.update(b[0])
        if len(seen)>cap: return len(seen)
    return len(seen)

if len(sys.argv)>1 and sys.argv[1]=="census":
    d=int(sys.argv[2]); e=int(sys.argv[3]); B=int(sys.argv[4]); nblk=int(sys.argv[5])
    for name,K,th in fields():
        vals=sorted(set(K(a+b*th) for a in range(-B,B+1) for b in range(-B,B+1)),key=str)
        cnt=0; hits=[]
        for c in itertools.product(vals,repeat=e):
            if c[-1]==0: continue
            cnt+=1
            nl=count_letters(K,d,list(c),nblk)
            if nl is not None and nl<=24: hits.append((c,nl))
        print("d=%d e=%d %s: %d polynomials, candidates (<= 24 letters in %d blocks):"%(d,e,name,cnt,nblk),hits)
        sys.stdout.flush()

if len(sys.argv)>1 and sys.argv[1]=="qbound":
    # sage t3_family.sage qbound d e B N p1,p2 : for P in Z[x], |c_j| <= B, c_e != 0, the index of the first
    # vanishing v over GF(p) for each prime p; over Q the first vanishing v (if any) vanishes modulo every
    # prime, so the largest of these indices is a lower bound for it (None = no zero up to level N).
    d=int(sys.argv[2]); e=int(sys.argv[3]); B=int(sys.argv[4]); N=int(sys.argv[5])
    ps=[int(t) for t in sys.argv[6].split(',')]
    dead=[]; alive=0
    for c in itertools.product(range(-B,B+1),repeat=e):
        if c[-1]==0: continue
        fz=[first_zero(GF(p),d,list(c),N//d+1) for p in ps]
        if any(z is None for z in fz): alive+=1
        else: dead.append((c,max(fz)))
    print("d=%d e=%d |c_j|<=%d, primes %s: no vanishing v up to level %d for %d polynomials; the others die at (index):"%(d,e,B,ps,N,alive))
    print(dead)
