# t1_verify.sage -- checks for the note t1_highdeg.tex (Task 1).
#  (A) the general Algorithm (Theorem thm:algo, explicit formula for X and Z_0 with shifted convergents
#      B_{m,s}) against the J-fraction of J = P(x) Jbar(x^d) computed directly, for a random normal
#      J-fraction Jbar (not self-referential) and for the self-referential product; many (d, e).
#      This is a consistency check of the formulas as typed in the note, not a proof.
#  (B) PROOF of Proposition prop:d2 (d = 2, e = 2, the (lambda, mu) form): symbolic identity, in the field of
#      rational functions of free parameters, between the (lambda, mu) recurrences and two consecutive blocks
#      of the general algorithm.
#  (C) PROOF of the initial values of Proposition prop:d2: symbolic, generic c_1, c_2, ubar, vbar.
import sys

# ---------------------------------------------------------------- the general algorithm, as in the note
def Bms(m,s,u,v,x):
    """shifted convergent B_{m,s}: B_{-1,s}=0, B_{0,s}=1, B_{k,s} = b_{s+k} B_{k-1,s} + a_{s+k} B_{k-2,s}"""
    if m<0: return 0*x
    B=[0*x+1, 1+u[s+1]*x]
    for k in range(2,m+1): B.append((1+u[s+k]*x)*B[k-1]-v[s+k-1]*x^2*B[k-2])
    return B[m]

def block(n,d,P,u,v,al,ta,ub,vb,x):
    """block n: returns (v_{dn}, [u_{dn+1..dn+d}], [v_{dn+1..dn+d-1}], alpha_{n+1}, tau_{n+1}) or None if a v vanishes.
       u, v: dicts of known letters; al, ta: dicts alpha_m, tau_m (m <= n); ub(i), vb(i): Jbar letters."""
    if n==0:
        X=1+ub(1)*x^d; Z0=vb(0)*P
    else:
        s=d*n-d
        kap=vb(n)/prod(v[s+j] for j in range(d))
        X =(1+ub(n+1)*x^d)*al[n]+kap*x^2*(v[s]*Bms(d-2,s+1,u,v,x)*al[n-1]+Bms(d-1,s,u,v,x)*ta[n-1])
        Z0=-(1+ub(n+1)*x^d)*ta[n]+kap*(v[s]*Bms(d-1,s+1,u,v,x)*al[n-1]+Bms(d,s,u,v,x)*ta[n-1])
    X=X.parent()(X); Z0=Z0.parent()(Z0)
    vdn=Z0[0]
    if vdn==0: return ('stop',d*n)
    W=[X,Z0/vdn]; us=[]; vs=[]
    for j in range(1,d):
        uj=W[j-1][1]-W[j][1]; vj=W[j][2]+uj*W[j][1]-W[j-1][2]
        if vj==0: return ('stop',d*n+j)
        us.append(uj); vs.append(vj)
        q,r=((1+uj*x)*W[j]-W[j-1]).quo_rem(vj*x^2); assert r==0
        W.append(q)
    a=W[d]; ud=W[d-1][1]-a[1]; us.append(ud)
    q,r=(W[d-1]-(1+ud*x)*a).quo_rem(x^2); assert r==0
    return vdn,us,vs,a,q

def run(K,d,c,N,ub=None,vb=None):
    """letters u_1.., v_0.. up to level >= N; self-referential if ub, vb are None (ubar_1 = -c_1, vbar_0 = 1)"""
    R=PolynomialRing(K,'x'); x=R.gen(); P=1+sum(K(cj)*x^(j+1) for j,cj in enumerate(c))
    u={}; v={}; al={0:R(1)}; ta={0:R(0)}
    UB=ub if ub else (lambda i: -K(c[0]) if i==1 else u[i])
    VB=vb if vb else (lambda i: K(1) if i==0 else v[i])
    n=0
    while d*n<=N:
        out=block(n,d,P,u,v,al,ta,UB,VB,x)
        if out[0]=='stop': return u,v,out[1]
        vdn,us,vs,a,t=out
        v[d*n]=vdn
        for j in range(d): u[d*n+1+j]=us[j]
        for j in range(d-1): v[d*n+1+j]=vs[j]
        al[n+1]=a; ta[n+1]=t; n+=1
    return u,v,None

def jfrac_series(K,f,N,y):
    u={}; v={}; g=f
    for k in range(N+1):
        if g[0]==0: return u,v,k
        v[k]=g[0]; h=v[k]/g; u[k+1]=h[1]; g=(1+u[k+1]*y-h).shift(-2)
    return u,v,None

def cf_series(K,ub,vb,M,S):
    """power series of the J-fraction with letters ub(1..), vb(0..), truncated at level M (exact to O(y^{2M}))"""
    y=S.gen(); A=[S(0),S(vb(0))]; B=[S(1),1+ub(1)*y]
    for k in range(1,M):
        A.append((1+ub(k+1)*y)*A[k]-vb(k)*y^2*A[k-1]); B.append((1+ub(k+1)*y)*B[k]-vb(k)*y^2*B[k-1])
    return A[M]/B[M]

def partA():
    print("(A) general algorithm vs direct J-fraction")
    set_random_seed(7); K=QQ; N=24
    for (d,e) in [(2,1),(2,2),(2,3),(2,4),(3,2),(3,3),(3,4),(3,5),(4,3),(4,4),(4,6),(5,5),(5,7)]:
        c=[K.random_element(num_bound=4,den_bound=3) for _ in range(e)]
        while c[-1]==0: c[-1]=K.random_element(num_bound=4,den_bound=3)
        # (1) random Jbar
        UBL=[None]+[K.random_element(num_bound=4,den_bound=3) for _ in range(N+3)]
        VBL=[K(1)]+[K.random_element(num_bound=4,den_bound=3) or K(1) for _ in range(N+3)]
        S=PowerSeriesRing(K,'y',default_prec=2*d*N+10); y=S.gen()
        Jb=cf_series(K,lambda i:UBL[i],lambda i:VBL[i],N+2,S)
        P=1+sum(c[j]*y^(j+1) for j in range(e))
        J=(P*Jb(y^d)).add_bigoh(2*N+4)
        ud,vd,stop=jfrac_series(K,J,N,y)
        u,v,st=run(K,d,c,N,lambda i:UBL[i],lambda i:VBL[i])
        if st is not None or stop is not None:
            okr="first zero v: algorithm v_%s, direct v_%s"%(st,stop)
        else:
            m=min(max(ud),max(u)); mv=min(max(vd),max(v))
            okr=all(u[i]==ud[i] for i in range(1,m+1)) and all(v[i]==vd[i] for i in range(mv+1))
        # (2) self-referential
        J2=S(1); t=0
        while d^t<2*N+6: J2*=P(y^(d^t)); t+=1
        J2=J2.add_bigoh(2*N+4)
        ud2,vd2,stop2=jfrac_series(K,J2,N,y)
        u2,v2,st2=run(K,d,c,N)
        if st2 is not None or stop2 is not None:
            ok2="first zero v: algorithm v_%s, direct v_%s"%(st2,stop2)
        else:
            m2=min(max(ud2),max(u2)); mv2=min(max(vd2),max(v2))
            ok2=all(u2[i]==ud2[i] for i in range(1,m2+1)) and all(v2[i]==vd2[i] for i in range(mv2+1))
        print("  (d,e)=(%d,%d): random Jbar: %s; self-referential: %s"%(d,e,okr,ok2))

# ---------------------------------------------------------------- (B) Proposition prop:d2
def lammu_step(uN,uN1,vNm1,vN,lam,mu,vb,ub,vbn):
    """Proposition prop:d2: from (u_N, u_{N+1}, v_{N-1}, v_N, lam_n, mu_n), N = 2n, and vbar_n, ubar_{n+1},
       vbar_{n+1}, compute v_{N+1}, u_{N+2}, v_{N+2}, u_{N+3}, lam_{n+1}, mu_{n+1}"""
    Q=mu*(uN^2+ub+vNm1)-lam*uN*vN-vb
    v1=lam*uN1-mu-Q/vN
    mu2=mu*vbn/(vN*v1)
    u2=lam+(uN1*Q+vN*(ub*lam-mu*uN+lam*vN))/(vN*v1)
    v2=u2*(lam-u2)+mu2-ub+Q/vN
    lam2=vbn*(mu*(uN1+u2)+lam*vN)/(vN*v1*v2)
    u3=lam-u2-lam2
    return v1,u2,v2,u3,lam2,mu2

def partB():
    print("(B) Proposition prop:d2 (lambda, mu form) = two blocks of the general algorithm, symbolically")
    names='U1 U2 V0 V1 a0 t0 a1 t1 ub1 vb0 ub2 vb1 c1 c2'.split()
    L=PolynomialRing(QQ,names); K=L.fraction_field(); G=[K(g) for g in L.gens()]
    U1,U2,V0,V1,a0,t0,a1,t1,ub1,vb0,ub2,vb1,c1,c2=G
    R=PolynomialRing(K,'x'); x=R.gen(); P=1+c1*x+c2*x^2
    n=5; d=2       # any n >= 1: the index only labels the letters
    u={2*n-1:U1,2*n:U2}; v={2*n-2:V0,2*n-1:V1}; al={n-1:1+a0*x,n:1+a1*x}; ta={n-1:R(t0),n:R(t1)}
    UB={n+1:ub1,n+2:ub2}; VB={n:vb0,n+1:vb1}
    o=block(n,d,P,u,v,al,ta,lambda i:UB[i],lambda i:VB[i],x)
    v[2*n]=o[0]; u[2*n+1],u[2*n+2]=o[1]; v[2*n+1]=o[2][0]; al[n+1]=o[3]; ta[n+1]=o[4]
    o2=block(n+1,d,P,u,v,al,ta,lambda i:UB[i],lambda i:VB[i],x)
    v[2*n+2]=o2[0]; u[2*n+3]=o2[1][0]
    lam=al[n][1]-u[2*n+1]; mu=ta[n][0]+v[2*n]
    lam_next=al[n+1][1]-u[2*n+3]; mu_next=ta[n+1][0]+v[2*n+2]
    got=lammu_step(u[2*n],u[2*n+1],v[2*n-1],v[2*n],lam,mu,vb0,ub1,vb1)
    want=(v[2*n+1],u[2*n+2],v[2*n+2],u[2*n+3],lam_next,mu_next)
    print("  v_{N+1}, u_{N+2}, v_{N+2}, u_{N+3}, lam_{n+1}, mu_{n+1}:",[g==w for g,w in zip(got,want)])
    # the relation of Lemma: alpha_n = 1 + (u_{2n+1} + lam_n) x, tau_n = mu_n - v_{2n} is the definition used here.
    # deg P <= 1 (m3): alpha = 1, tau = 0 means lam_n = -u_{2n+1}, mu_n = v_{2n}; check that the step preserves it
    al0={n-1:R(1),n:R(1)}; ta0={n-1:R(0),n:R(0)}
    u0={2*n-1:U1,2*n:U2}; v0={2*n-2:V0,2*n-1:V1}
    P1=1+c1*x
    o=block(n,d,P1,u0,v0,al0,ta0,lambda i:UB[i],lambda i:VB[i],x)
    print("  deg P <= 1 (alpha_n = 1, tau_n = 0): block gives alpha_{n+1} = 1, tau_{n+1} = 0:", o[3]==1 and o[4]==0)

# ---------------------------------------------------------------- (C) initial values of prop:d2
def partC():
    print("(C) initial values of Proposition prop:d2, symbolically (generic c1, c2, ubar, vbar)")
    L=PolynomialRing(QQ,'c1 c2 ub1 ub2 vb0 vb1'.split()); K=L.fraction_field()
    c1,c2,ub1,ub2,vb0,vb1=[K(g) for g in L.gens()]
    R=PolynomialRing(K,'x'); x=R.gen(); P=1+c1*x+c2*x^2
    UB={1:ub1,2:ub2}; VB={0:vb0,1:vb1}
    u={}; v={}; al={0:R(1)}; ta={0:R(0)}
    for n in (0,1):
        o=block(n,2,P,u,v,al,ta,lambda i:UB[i],lambda i:VB[i],x)
        v[2*n]=o[0]; u[2*n+1],u[2*n+2]=o[1]; v[2*n+1]=o[2][0]; al[n+1]=o[3]; ta[n+1]=o[4]
    lam1=al[1][1]-u[3]; mu1=ta[1][0]+v[2]
    # formulas of the note
    V1=c2-c1^2-ub1; U2=c1+c1*c2/V1; T1=c2+c1*c2*U2/V1; V2=vb1/V1-T1; LAM1=vb1*U2/(V1*V2); U3=-c1*c2/V1-LAM1
    checks=[("v_0",v[0],vb0),("u_1",u[1],-c1),("v_1",v[1],V1),("u_2",u[2],U2),("v_2",v[2],V2),("u_3",u[3],U3),
            ("lam_1",lam1,LAM1),("mu_1",mu1,vb1/V1),("alpha_1",al[1],1-c1*c2/V1*x),("tau_1",ta[1],R(T1))]
    print("  ",[(nm,a==b) for nm,a,b in checks])
    # self-referential specialization: ubar_1 = u_1 = -c1, vbar_0 = 1, vbar_1 = v_1
    # self-referential specialization: vbar_1 = v_1 (then mu_1 = 1 and lam_1 = u_2/v_2)
    def sr(f): return K(L(f.numerator()).subs({L('vb1'):L(V1.numerator())*1})/1)/K(L(f.denominator()).subs({L('vb1'):L(V1.numerator())})) if V1.denominator()==1 else None
    mu1s=sr(mu1); lam1s=sr(lam1); u2s=sr(u[2]); v2s=sr(v[2])
    print("   self-referential (vbar_1 = v_1): mu_1 = 1:",mu1s==1,"; lam_1 = u_2/v_2:",lam1s==u2s/v2s)

if __name__=='__main__' or True:
    which=sys.argv[1:] or ['A','B','C']
    if 'B' in which: partB()
    if 'C' in which: partC()
    if 'A' in which: partA()
