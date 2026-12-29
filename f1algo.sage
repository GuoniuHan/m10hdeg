# f1algo.sage -- Algorithm II for J(x) = P(x) Jbar(x^d) with deg P = e arbitrary (also e >= d).
#
# Lemma (Cramer):  (P Abar_n(x^d), Bbar_n(x^d)) = alpha_n(x) Pi_{dn} + x^2 tau_n(x) Pi_{dn-1},
#   Pi_N = (A_N, B_N), alpha_n(0) = 1, deg alpha_n <= r, deg tau_n <= r-1, r = e-d+1 (alpha=1, tau=0 if r<=0).
# Block n (n >= 0) computes v_{dn}, u_{dn+1}, v_{dn+1}, ..., v_{dn+d-1}, u_{dn+d} and alpha_{n+1}, tau_{n+1}:
#   R = (1 + ubar_{n+1} x^d) (alpha_n, x^2 tau_n) - vbar_n x^{2d} g_n,
#   g_n = coordinates of (P Abar_{n-1}(x^d), Bbar_{n-1}(x^d)) in the basis (Pi_{dn}, Pi_{dn-1})
#       = T_{n-1}^{-1} (alpha_{n-1}, x^2 tau_{n-1}),  g_0 = (0, P x^{2-2d});
#   v_{dn} = Z0(0) with Z0 = -R[1]/x^2,  Z = Z0/v_{dn},  X = R[0];
#   then the descent W_0 = X, W_1 = Z, W_{j-1} = (1+u x) W_j - v x^2 W_{j+1} (j = 1..d-1) gives the letters,
#   alpha_{n+1} = W_d, u_{dn+d} = [x]W_{d-1} - [x]alpha_{n+1}, tau_{n+1} = (W_{d-1} - (1+u_{dn+d}x) alpha_{n+1})/x^2.
# T_n = prod_{j=dn+1}^{dn+d} [[b_j,1],[a_j,0]], b_j = 1+u_j x, a_j = -v_{j-1} x^2.
# Only divisions by v's.  Self-referential case: ubar = u, vbar = v (ubar_1 = u_1 = -c_1, vbar_0 = v_0 = 1).

def make_ring(F):
    R=PolynomialRing(F,'x'); return R, R.fraction_field()

def coeff(f,k):
    f=f.numerator()/f.denominator() if hasattr(f,'numerator') else f
    return f.numerator()[k]/f.denominator()[0] if f.denominator().degree()==0 else None

def algoII(F,d,c,N,ubar=None,vbar=None):
    """c = [c_1,...,c_e]; returns lists u (u[0]=None), v, alphas, taus, up to level >= N.
       ubar(i), vbar(i): functions; None = self-referential.  Returns None at the first v = 0
       (then also returns the index), as (None, n)."""
    R,K=make_ring(F); x=K(R.gen())
    P=1+sum(F(cj)*x^(j+1) for j,cj in enumerate(c))
    u=[None]; v=[]
    def ub(i): return ubar(i) if ubar else (u[i] if i<len(u) else (-F(c[0]) if i==1 else None))
    def vb(i): return vbar(i) if vbar else (v[i] if i<len(v) else (F(1) if i==0 else None))
    alpha,tau=K(1),K(0); g=(K(0),P*x^(2-2*d)); n=0
    alphas=[alpha]; taus=[tau]
    while len(v)<=N:
        Rv=[(1+ub(n+1)*x^d)*alpha-vb(n)*x^(2*d)*g[0], (1+ub(n+1)*x^d)*x^2*tau-vb(n)*x^(2*d)*g[1]]
        Z0=R(-Rv[1]/x^2); X=R(Rv[0])
        vdn=Z0[0]
        if vdn==0: return None,d*n
        v.append(vdn); W=[X,Z0/vdn]
        for j in range(1,d):
            uj=W[j-1][1]-W[j][1]; vj=W[j][2]+uj*W[j][1]-W[j-1][2]
            u.append(uj)
            if vj==0: return None,d*n+j
            v.append(vj)
            W.append(R(((1+uj*R.gen())*W[j]-W[j-1])/(vj*R.gen()^2)))
        a1=W[d]; ud=W[d-1][1]-a1[1]; u.append(ud)
        t1=R((W[d-1]-(1+ud*R.gen())*a1)/R.gen()^2)
        # g_{n+1} = T_n^{-1} (alpha_n, x^2 tau_n)
        T=matrix(K,[[1,0],[0,1]])
        for j in range(d*n+1,d*n+d+1):
            T=T*matrix(K,[[1+u[j]*x,1],[-v[j-1]*x^2,0]])
        gv=T.inverse()*vector(K,[alpha,x^2*tau]); g=(gv[0],gv[1])
        alpha,tau=K(a1),K(t1); alphas.append(alpha); taus.append(tau); n+=1
    return u,v,alphas,taus

def jfrac_direct(F,d,c,N):
    """J-fraction of prod P(x^{d^t}) by Stieltjes' algorithm on the power series (for checking)"""
    S=PowerSeriesRing(F,'y',default_prec=2*N+8); y=S.gen()
    P=lambda z: 1+sum(F(cj)*z^(j+1) for j,cj in enumerate(c))
    J=S(1); t=0
    while d^t<=2*N+8: J*=P(y^(d^t)); t+=1
    J=J.add_bigoh(2*N+6)
    u=[None]; v=[]; gg=J
    for k in range(N+1):
        if gg[0]==0: return u,v,k
        v.append(gg[0]); h=v[-1]/gg; u.append(h[1]); gg=(1+u[-1]*y-h).shift(-2)
    return u,v,None

if __name__=='__main__' or True:
    import sys
    if len(sys.argv)>1 and sys.argv[1]=='test':
        set_random_seed(1)
        for (d,e) in [(2,1),(3,2),(2,2),(2,3),(2,4),(3,3),(3,4),(3,5),(4,4),(4,6),(5,7)]:
            for trial in range(2):
                c=[QQ.random_element(num_bound=5,den_bound=4) for _ in range(e)]
                while c[-1]==0 or c[0]==0: c=[QQ.random_element(num_bound=5,den_bound=4) for _ in range(e)]
                N=30
                out=algoII(QQ,d,c,N)
                ud,vd,stop=jfrac_direct(QQ,d,c,N)
                if out[0] is None: print((d,e),c,"algorithm stops at v_%d=0; direct stops at"%out[1],stop); continue
                u,v,al,ta=out
                m=min(len(u),len(ud)); mv=min(len(v),len(vd))
                ok=u[1:m]==ud[1:m] and v[:mv]==vd[:mv]
                print((d,e),"P coeffs",c,": agree up to u_%d, v_%d:"%(m-1,mv-1),ok,
                      " max deg alpha,tau:",max(a.numerator().degree() for a in al),max(t.numerator().degree() if t!=0 else -1 for t in ta))
