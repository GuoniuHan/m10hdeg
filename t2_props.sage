# t2_props.sage -- proofs (symbolic identity checks) of the compact propositions of t2_general.tex
#   Prop rec23 : (d,e) = (2,3), formulas with abbreviations w, E1, E2, z_i, y_i
#   Prop rec33 : (d,e) = (3,3), formulas with abbreviations w, sigma, G1, E1, E2
#   Prop recdd : e = d (r = 1), closed form of X and Z0 for d = 2,3,4,5
# Each is compared, as rational functions of the generic inputs, with the saved file t2_recurrence_d<d>_e<e>.txt
# (or, for e = d >= 5, with the explicit g_n form, generated on the fly).  An identity in a function field is a proof.
# Also: initial values (k = -1) of rec23, rec33 in terms of c_j, and the base change d -> d^2 (goal 5).
import sys
HD=''
load(HD+'t2_check.sage')
load(HD+'t2_gen_recurrence.sage')

def normal_random_P(d,e,N):
    """random P over QQ (c_1, c_e != 0) whose product is normal up to level N; returns c and run_file output"""
    while True:
        c=[QQ.random_element(num_bound=5,den_bound=3) for _ in range(e)]
        if c[-1]==0 or c[0]==0: continue
        out=run_file(QQ,d,e,c,N)
        if out is not None: return c,out

def generic_env(d,e):
    r=e-d+1
    names=['u%dk%d'%(d,j) for j in range(1,d+1)]+['v%dk%d'%(d,j) for j in range(d)]+['baruk2','barvk1']
    names+=['alk%d_%d'%(t,i) for t in (0,1) for i in range(1,r+1)]+['tauk%d_%d'%(t,i) for t in (0,1) for i in range(r)]
    Rg=PolynomialRing(QQ,names); K=Rg.fraction_field(); G={nm:K(Rg(nm)) for nm in names}
    return K,G

def file_outputs(d,e,K,G):
    pre,post=load_rec(d,e); env=run_lines(K,pre+post,dict(G)); r=e-d+1
    outs=['v%dk%d'%(d,d)]+['u%dk%d'%(d,j) for j in range(d+1,2*d+1)]+['v%dk%d'%(d,j) for j in range(d+1,2*d)]
    outs+=['alk2_%d'%i for i in range(1,r+1)]+['tauk2_%d'%i for i in range(r)]
    return {o:env[o] for o in outs}

def descent(X,Z0,d):
    """the Euclid descent (same as f1algo): returns dict of the letters and alpha, tau (polys)"""
    R=X.parent(); x=R.gen(); vd=Z0[0]; W=[X,Z0/vd]; U=[]; V=[vd]
    for j in range(1,d):
        uj=W[j-1][1]-W[j][1]; vj=W[j][2]+uj*W[j][1]-W[j-1][2]; U.append(uj); V.append(vj)
        W.append(R(((1+uj*x)*W[j]-W[j-1])/(vj*x^2)))
    a1=W[d]; ud=W[d-1][1]-a1[1]; U.append(ud); t1=R((W[d-1]-(1+ud*x)*a1)/x^2)
    return U,V,a1,t1

def rec23(G):
    """Proposition rec23, written exactly as in t2_general.tex"""
    U=lambda j:G['u2k%d'%j]; V=lambda j:G['v2k%d'%j]
    ub,vb=G['baruk2'],G['barvk1']
    a1,a2,t0,t1=G['alk1_1'],G['alk1_2'],G['tauk1_0'],G['tauk1_1']
    p1,p2,s0,s1=G['alk0_1'],G['alk0_2'],G['tauk0_0'],G['tauk0_1']      # alpha_k = 1+p1 x+p2 x^2, tau_k = s0+s1 x
    rho=vb/(V(0)*V(1))
    w=rho*(V(0)+s0); E1=rho*(V(0)*p1+U(1)*s0+s1); E2=rho*(V(0)*p2+U(1)*s1)
    V2=w-t0
    z1=(U(2)*w+E1-t1)/V2
    z2=(U(2)*E1+E2-vb*s0/V(0)-ub*t0)/V2
    z3=(U(2)*E2-vb*s1/V(0)-ub*t1)/V2
    U3=a1-z1; V3=z2+U3*z1-w-a2-ub
    y1=(z3+U3*z2-ub*a1-E1)/V3; y2=(U3*z3-ub*a2-E2)/V3
    U4=z1-y1
    return {'v2k2':V2,'u2k3':U3,'v2k3':V3,'u2k4':U4,'alk2_1':y1,'alk2_2':y2,'tauk2_0':z2-y2-U4*y1,'tauk2_1':z3-U4*y2}

def rec33(G):
    """Proposition rec33, written exactly as in t2_general.tex"""
    U=lambda j:G['u3k%d'%j]; V=lambda j:G['v3k%d'%j]
    ub,vb=G['baruk2'],G['barvk1']
    a,t,p,s=G['alk1_1'],G['tauk1_0'],G['alk0_1'],G['tauk0_0']        # alpha_{k+1}=1+a x, tau_{k+1}=t, alpha_k=1+p x, tau_k=s
    sig=vb/(V(1)*V(2)); w=sig*(V(0)+s)/V(0)
    G1=sig*p+U(1)*(w-sig)
    E1=sig*(U(2)+p)+(U(1)+U(2))*(w-sig)
    E2=sig*U(2)*p+(U(1)*U(2)-V(1))*(w-sig)
    X1,X2,X3,X4=a,w,ub+E1,ub*a+E2
    V3=w-t
    z1=(U(3)*w+E1)/V3; z2=(U(3)*E1+E2-V(2)*w)/V3; z3=(U(3)*E2-V(2)*G1-ub*t)/V3
    U4=a-z1; V4=z2+U4*z1-X2
    y1=(z3+U4*z2-X3)/V4; y2=(U4*z3-X4)/V4
    U5=z1-y1; V5=y2+U5*y1-z2
    a2=(U5*y2-z3)/V5; U6=y1-a2
    return {'v3k3':V3,'u3k4':U4,'v3k4':V4,'u3k5':U5,'v3k5':V5,'u3k6':U6,'alk2_1':a2,'tauk2_0':y2-U6*a2}

def recdd_XZ(d,G):
    """Proposition recdd (e = d): X, Z0 in closed form"""
    K=G['barvk1'].parent(); Rx=PolynomialRing(K,'x'); x=Rx.gen()
    u=lambda j:G['u%dk%d'%(d,j)]; v=lambda j:G['v%dk%d'%(d,j)]
    def B(m,s):
        if m<0: return Rx(0)
        P0,P1=Rx(1),(1+u(s+1)*x if m>=1 else Rx(1))
        if m==0: return P0
        for t in range(2,m+1): P0,P1=P1,(1+u(s+t)*x)*P1-v(s+t-1)*x^2*P0
        return P1
    ub,vb=G['baruk2'],G['barvk1']; a,t,p,s=G['alk1_1'],G['tauk1_0'],G['alk0_1'],G['tauk0_0']
    sig=vb/prod(v(j) for j in range(1,d)); w=sig*(v(0)+s)/v(0)
    X=(1+ub*x^d)*(1+a*x)+x^2*(sig*(1+p*x)*B(d-2,1)+(w-sig)*B(d-1,0))
    Z0=-(1+ub*x^d)*t+sig*(1+p*x)*B(d-1,1)+(w-sig)*B(d,0)
    return X,Z0

ONLY_BASE=len(sys.argv)>1 and sys.argv[1]=='base'
if sys.argv[0].find('t2_props')>=0 and not ONLY_BASE:
    print("== Prop rec23 = file t2_recurrence_d2_e3.txt (generic inputs):")
    K,G=generic_env(2,3); ref=file_outputs(2,3,K,G); mine=rec23(G)
    print("   ", all(ref[o]==mine[o] for o in ref), sorted(ref)==sorted(mine))
    print("== Prop rec33 = file t2_recurrence_d3_e3.txt (generic inputs):")
    K,G=generic_env(3,3); ref=file_outputs(3,3,K,G); mine=rec33(G)
    print("   ", all(ref[o]==mine[o] for o in ref), sorted(ref)==sorted(mine))
    print("== Prop recdd (e = d): closed form of X, Z0 = explicit g_n form (generic inputs):")
    for d in [2,3,4,5]:
        K,G=generic_env(d,d); X,Z0=recdd_XZ(d,G)
        Rx=X.parent(); x=Rx.gen(); Kx=Rx.fraction_field()
        u=lambda j:G['u%dk%d'%(d,j)]; v=lambda j:G['v%dk%d'%(d,j)]
        T=matrix(Kx,[[1,0],[0,1]])
        for j in range(1,d+1): T=T*matrix(Kx,[[1+u(j)*x,1],[-v(j-1)*x^2,0]])
        g=T.inverse()*vector(Kx,[1+G['alk0_1']*x,x^2*G['tauk0_0']])
        ub,vb=G['baruk2'],G['barvk1']
        R0=(1+ub*x^d)*(1+G['alk1_1']*x)-vb*x^(2*d)*g[0]; R1=(1+ub*x^d)*x^2*G['tauk1_0']-vb*x^(2*d)*g[1]
        print("   d=%d:"%d, Kx(X)==R0 and Kx(-x^2*Z0)==R1)
    print("== Lemma (reduction along the sequence): [x]alpha_n = -(u_1+...+u_{dn}),  tau_{n}(0) = w_{n} - v_{dn},")
    print("   w_0 = vbar_0, w_n = vbar_n w_{n-1}/(v_{dn-d}...v_{dn-1})   [numerical, self-referential, (d,e) in the six cases, n<=12]")
    set_random_seed(3)
    for (d,e) in [(2,2),(2,3),(2,4),(3,3),(3,4),(4,4)]:
        c,(u,v,AL,TA)=normal_random_P(d,e,d*13)
        w=[v[0]]; ok=True
        for n in range(1,13):
            w.append(v[n]*w[-1]/prod(v[d*n-d:d*n]))
            ok=ok and AL[n][1]==-sum(u[1:d*n+1]) and TA[n][0]==w[n]-v[d*n]
        print("   (d,e)=(%d,%d):"%(d,e),ok)
    print("== initial values (k = -1): X = 1 + ubar_1 x^d, Z0 = vbar_0 P, self-referential ubar_1 = -c_1, vbar_0 = 1")
    for (d,e) in [(2,3),(3,3)]:
        Kc=PolynomialRing(QQ,['c%d'%j for j in range(1,e+1)]).fraction_field(); cs=Kc.gens()
        R=PolynomialRing(Kc,'x'); x=R.gen(); P=1+sum(cs[j]*x^(j+1) for j in range(e))
        U,V,a1,t1=descent(1-cs[0]*x^d,P,d)
        print("   (d,e)=(%d,%d): v_0..v_%d ="%(d,e,d-1),[factor(t) for t in V]," u_1..u_%d ="%d,[factor(t) for t in U])
        print("        alpha_1 =",[factor(t) for t in a1.list()]," tau_1 =",[factor(t) for t in t1.list()])
if sys.argv[0].find('t2_props')>=0 and not ONLY_BASE:
    print("== Prop degrees: [x^r]alpha_n = c_e [x^{n-1}]Abar_n [x^{dn-1}]B_{dn-1}/(v_0..v_{dn-1}),")
    print("   [x^{r-1}]tau_n = -c_e [x^{n-1}]Abar_n [x^{dn}]B_{dn}/(v_0..v_{dn-1})   [numerical, self-referential, n<=10]")
    load(HD+'t2_structure.sage')
    set_random_seed(6)
    for (d,e) in [(2,2),(2,3),(2,4),(3,3),(3,4),(4,4)]:
        r=e-d+1
        c,(u,v,AL,TA)=normal_random_P(d,e,d*11); A,B=convergents(QQ,u,v,d*10+1); ok=True
        for n in range(1,11):
            pv=prod(v[:d*n]); la=A[n][n-1]
            ok=ok and AL[n][r]==c[-1]*la*B[d*n-1][d*n-1]/pv and TA[n][r-1]==-c[-1]*la*B[d*n][d*n]/pv
        print("   (d,e)=(%d,%d):"%(d,e),ok)
    print("== Theorem back: vbar_{n-1} x^{2d} theta_{n-2} = -T_{n-2} T_{n-1} theta_n  mod (1 + ubar_n x^d)   [numerical, n=2..9]")
    set_random_seed(8)
    for (d,e) in [(2,2),(2,3),(2,4),(3,3),(3,4),(4,4)]:
        c,(u,v,AL,TA)=normal_random_P(d,e,d*11); R=PolynomialRing(QQ,'x'); x=R.gen(); ok=True
        def Tm(n):
            T=matrix(R,[[1,0],[0,1]])
            for j in range(d*n+1,d*n+d+1): T=T*matrix(R,[[1+u[j]*x,1],[-v[j-1]*x^2,0]])
            return T
        th=lambda n: vector(R,[R(AL[n]),x^2*R(TA[n])])
        for n in range(2,10):
            D=1+u[n]*x^d
            lhs=v[n-1]*x^(2*d)*th(n-2)+Tm(n-2)*Tm(n-1)*th(n)
            ok=ok and all(f%D==0 for f in lhs)
        print("   (d,e)=(%d,%d):"%(d,e),ok)
    print("== two-branch continuant: x^2 Q_m = K(b'_r..b'_1, 0, b_{s+1}..b_{s+m}; a'_r..a'_2, a'_1, -a_{s+1}, a_{s+2}..a_{s+m})")
    print("   with alpha_{n-1} = K(b'_1..b'_r), tau_{n-1} = -v'_0 K(b'_2..b'_r)   [symbolic, r=1,2,3, m=1..4]")
    for r in [1,2,3]:
        names=['g%d'%i for i in range(1,r+1)]+['h%d'%i for i in range(r)]+['U%d'%j for j in range(1,6)]+['V%d'%j for j in range(0,5)]
        Rg=PolynomialRing(QQ,names); Kg=Rg.fraction_field(); Rx=PolynomialRing(Kg,'x'); x=Rx.gen(); G={nm:Kg(Rg(nm)) for nm in names}
        bp=lambda i:1+G['g%d'%i]*x; ap=lambda i:-G['h%d'%(i-1)]*x^2       # ghost b'_i, a'_i = -v'_{i-1} x^2
        b=lambda j:1+G['U%d'%j]*x; a=lambda j:-G['V%d'%(j-1)]*x^2          # real, s = 0
        def K(cs,ls):
            P0,P1=Rx(1),cs[0]
            for i in range(1,len(cs)): P0,P1=P1,cs[i]*P1+ls[i-1]*P0
            return P1
        al=K([bp(i) for i in range(1,r+1)],[ap(i) for i in range(2,r+1)])
        ta=-G['h0']*(K([bp(i) for i in range(2,r+1)],[ap(i) for i in range(3,r+1)]) if r>=2 else 1)
        def Bm(m,s):
            if m<0: return Rx(0)
            if m==0: return Rx(1)
            return K([b(s+i) for i in range(1,m+1)],[a(s+i) for i in range(2,m+1)])
        ok=True
        for m in range(1,5):
            Q=G['V0']*Bm(m-1,1)*al+Bm(m,0)*ta
            seq=[bp(i) for i in range(r,0,-1)]+[Rx(0)]+[b(j) for j in range(1,m+1)]
            lks=[ap(i) for i in range(r,1,-1)]+[ap(1),-a(1)]+[a(j) for j in range(2,m+1)]
            ok=ok and x^2*Q==K(seq,lks)
        print("   r=%d:"%r,ok)

if sys.argv[0].find('t2_props')>=0:
    print("== goal 5, base change: J = P(x) J(x^d) = P(x)P(x^d) J(x^{d^2}); the algorithm for (d^2, e+de) gives the same")
    print("   letters, and its state satisfies G'_n = G_{dn}(x) G_n(x^d), G_n = M_{dn}^{-1}[Y_n, Y_{n-1}] (numerical)")
    def Gmats(F,d,c,u,v,AL,TA,nmax):
        R=PolynomialRing(F,'x'); x=R.gen(); K=R.fraction_field(); out=[]
        for n in range(1,nmax+1):
            T=matrix(K,[[1,0],[0,1]])
            for j in range(d*n-d+1,d*n+1): T=T*matrix(K,[[1+u[j]*x,1],[-v[j-1]*x^2,0]])
            al0=R(AL[n-1]); ta0=R(TA[n-1]); g=T.inverse()*vector(K,[al0,x^2*ta0])
            out.append(matrix(K,[[R(AL[n]),g[0]],[x^2*R(TA[n]),g[1]]]))
        return out
    set_random_seed(4)
    for (d,e) in [(2,1),(2,2),(2,3),(3,3)]:
        R=PolynomialRing(QQ,'x'); x=R.gen(); d2=d*d; N=d2*3+1
        while True:
            c=[QQ.random_element(num_bound=4,den_bound=3) for _ in range(e)]
            if c[-1]==0 or c[0]==0: continue
            P=1+sum(c[j]*x^(j+1) for j in range(e)); P2=P*P(x^d); c2=P2.list()[1:]; e2=P2.degree()
            o1=algoII(QQ,d,c,N)
            if o1[0] is not None: break
        o2=algoII(QQ,d2,c2,N)
        same=o1[0][1:N]==o2[0][1:N] and o1[1][:N]==o2[1][:N]
        if e>=d:
            u,v,_,_=o1
            AL=[[t.numerator()[i]/t.denominator()[0] for i in range(e-d+2)] for t in o1[2]]
            TA=[[t.numerator()[i]/t.denominator()[0] for i in range(max(e-d+1,1))] if t!=0 else [0]*(e-d+1) for t in o1[3]]
            AL2=[[t.numerator()[i]/t.denominator()[0] for i in range(e2-d2+2)] for t in o2[2]]
            TA2=[[t.numerator()[i]/t.denominator()[0] for i in range(e2-d2+1)] if t!=0 else [0]*(e2-d2+1) for t in o2[3]]
            G1=Gmats(QQ,d,c,u,v,AL,TA,d*3); G2=Gmats(QQ,d2,c2,u,v,AL2,TA2,3)
            K=G1[0].base_ring(); y=K.gen()
            comp=all(G2[n-1]==G1[d*n-1]*G1[n-1].apply_map(lambda f:f(y^d)) for n in range(1,4))
        else: comp='(r <= 0: alpha = 1, tau = 0 on both sides)'
        print("   (d,e)=(%d,%d) -> (%d,%d): same letters to level %d: %s;  G'_n = G_{dn}(x) G_n(x^d) (n=1..3): %s"%(d,e,d2,e2,N-1,same,comp))
