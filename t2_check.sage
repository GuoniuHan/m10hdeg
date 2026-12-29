# t2_check.sage -- checks of the saved block formulas t2_recurrence_d<d>_e<e>.txt
#   (1) SYMBOLIC: the explicit form of X, Z0 (lines X<i>, Zr<i>) equals the README form
#       R = (1+ubar x^d)(alpha_n, x^2 tau_n) - vbar x^{2d} T_{n-1}^{-1}(alpha_{n-1}, x^2 tau_{n-1}),
#       as rational functions of the generic inputs (identity in a function field = proof).
#   (2) NUMERICAL: the files, evaluated block by block, reproduce the direct J-fraction of
#       J = P(x) Jbar(x^d), both self-referential (Jbar = J) and for a random finite J-fraction Jbar,
#       and the alpha_n, tau_n of f1algo.sage.
# Usage: sage t2_check.sage            (all six files)   -> output saved in t2_results.txt by the caller
import sys, re
HD=''
load(HD+'f1algo.sage')

def load_rec(d,e):
    lines=open(HD+'t2_recurrence_d%d_e%d.txt'%(d,e)).read().splitlines()
    assert lines[0].startswith('d= %d ; e= %d '%(d,e))
    pre=[]; post=[]; cur=pre
    for ln in lines[1:]:
        if ln.startswith('# descent'): cur=post; continue
        if ln.startswith('#') or not ln.strip(): continue
        lhs,rhs=ln.split(' = ',1)
        rhs=re.sub(r'(?<![A-Za-z_0-9])(\d+)(?![A-Za-z_0-9])',r'_F(\1)',rhs.replace('^','**'))
        cur.append((lhs.strip(),compile(rhs,'<rec>','eval')))
    return pre,post

def run_lines(F,lines,env):
    env['_F']=F
    for name,code in lines:
        try: val=F(eval(code,{},env))
        except ZeroDivisionError: return None
        env[name]=val
        if name[0]=='v' and val==0: return None
    return env

def run_file(F,d,e,c,N,ubar=None,vbar=None):
    """letters u (u[0]=None), v and alpha_n, tau_n (coefficient lists) from the saved formulas;
       ubar(i), vbar(i) functions (None = self-referential).  Stops at level >= N or at a zero v."""
    r=e-d+1; pre,post=load_rec(d,e)
    u=[None]; v=[]
    ub=lambda i: ubar(i) if ubar else (u[i] if i>=1 and i<len(u) else -F(c[0]))
    vb=lambda i: vbar(i) if vbar else (v[i] if i<len(v) else F(1))
    # initial block k=-1
    env={'baruk2':ub(1),'barvk1':vb(0)}
    for i in range(1,d+r+1): env['X%d'%i]=F(0)
    env['X%d'%d]=ub(1)
    cc=[F(1)]+[F(t) for t in c]
    for i in range(e+1): env['Zr%d'%i]=vb(0)*cc[i]
    env=run_lines(F,post,env)
    if env is None: return None
    v.append(env['v%dk%d'%(d,d)])
    for j in range(1,d):
        u.append(env['u%dk%d'%(d,d+j)]); v.append(env['v%dk%d'%(d,d+j)])
    u.append(env['u%dk%d'%(d,2*d)])
    AL=[[F(1)]+[F(0)]*r, [F(1)]+[env['alk2_%d'%i] for i in range(1,r+1)]]
    TA=[[F(0)]*r, [env['tauk2_%d'%i] for i in range(r)]]
    n=1
    while len(v)<=N:
        k=n-1
        env={'baruk2':ub(n+1),'barvk1':vb(n)}
        for j in range(1,d+1): env['u%dk%d'%(d,j)]=u[d*k+j]
        for j in range(0,d): env['v%dk%d'%(d,j)]=v[d*k+j]
        for i in range(1,r+1): env['alk0_%d'%i]=AL[n-1][i]; env['alk1_%d'%i]=AL[n][i]
        for i in range(r): env['tauk0_%d'%i]=TA[n-1][i]; env['tauk1_%d'%i]=TA[n][i]
        env=run_lines(F,pre+post,env)
        if env is None: return None
        v.append(env['v%dk%d'%(d,d)])
        for j in range(1,d):
            u.append(env['u%dk%d'%(d,d+j)]); v.append(env['v%dk%d'%(d,d+j)])
        u.append(env['u%dk%d'%(d,2*d)])
        AL.append([F(1)]+[env['alk2_%d'%i] for i in range(1,r+1)])
        TA.append([env['tauk2_%d'%i] for i in range(r)])
        n+=1
    return u,v,AL,TA

def jfrac_series(f,N):
    S=f.parent(); y=S.gen(); u=[None]; v=[]; g=f
    for k in range(N+1):
        if g[0]==0: return u,v,k
        v.append(g[0]); h=v[-1]/g; u.append(h[1]); g=(1+u[-1]*y-h).shift(-2)
    return u,v,None

def series_of_jfrac(S,ub,vb,M,prec):
    """power series of the finite J-fraction vb0/(1+ub1 y - vb1 y^2/(1+ub2 y - ... )), depth M"""
    y=S.gen(); t=S(0)
    for i in range(M,0,-1):
        t=(vb[i-1] if i==1 else vb[i-1]*y^2)/(1+ub[i]*y-t) if i>1 else vb[0]/(1+ub[1]*y-t)
    return t.add_bigoh(prec)

def symbolic_check(d,e):
    """(1): lines X<i>, Zr<i> versus the T^{-1} form of README, generic inputs"""
    r=e-d+1; pre,post=load_rec(d,e)
    names=['u%dk%d'%(d,j) for j in range(1,d+1)]+['v%dk%d'%(d,j) for j in range(d)]+['baruk2','barvk1']
    names+=['alk%d_%d'%(t,i) for t in (0,1) for i in range(1,r+1)]+['tauk%d_%d'%(t,i) for t in (0,1) for i in range(r)]
    Rg=PolynomialRing(QQ,names); K=Rg.fraction_field(); G={nm:K(Rg(nm)) for nm in names}
    env=dict(G); env=run_lines(K,pre,env)
    Rx=PolynomialRing(K,'x'); x=Rx.gen(); Kx=Rx.fraction_field()
    u=lambda j:G['u%dk%d'%(d,j)]; v=lambda j:G['v%dk%d'%(d,j)]
    T=matrix(Kx,[[1,0],[0,1]])
    for j in range(1,d+1): T=T*matrix(Kx,[[1+u(j)*x,1],[-v(j-1)*x^2,0]])
    al0=1+sum(G['alk0_%d'%i]*x^i for i in range(1,r+1)); ta0=sum(G['tauk0_%d'%i]*x^i for i in range(r))
    al1=1+sum(G['alk1_%d'%i]*x^i for i in range(1,r+1)); ta1=sum(G['tauk1_%d'%i]*x^i for i in range(r))
    g=T.inverse()*vector(Kx,[al0,x^2*ta0])
    ub,vb=G['baruk2'],G['barvk1']
    Rv=[(1+ub*x^d)*al1-vb*x^(2*d)*g[0],(1+ub*x^d)*x^2*ta1-vb*x^(2*d)*g[1]]
    Xf=1+sum(env['X%d'%i]*x^i for i in range(1,d+r+1)); Zf=sum(env['Zr%d'%i]*x^i for i in range(e+1))
    return Kx(Xf)==Rv[0] and Kx(-x^2*Zf)==Rv[1]

def symbolic_descent_check(d,e):
    """(1'): the descent lines versus f1algo's descent, for generic X (deg d+r, X(0)=1) and Z0 (deg e)"""
    r=e-d+1; pre,post=load_rec(d,e)
    names=['X%d'%i for i in range(1,d+r+1)]+['Zr%d'%i for i in range(e+1)]
    Rg=PolynomialRing(QQ,names); K=Rg.fraction_field(); G={nm:K(Rg(nm)) for nm in names}
    env=run_lines(K,post,dict(G))
    R=PolynomialRing(K,'x'); x=R.gen()
    X=1+sum(G['X%d'%i]*x^i for i in range(1,d+r+1)); Z0=sum(G['Zr%d'%i]*x^i for i in range(e+1))
    vdn=Z0[0]; W=[X,Z0/vdn]; U=[]; V=[vdn]
    for j in range(1,d):
        uj=W[j-1][1]-W[j][1]; vj=W[j][2]+uj*W[j][1]-W[j-1][2]; U.append(uj); V.append(vj)
        W.append(R(((1+uj*x)*W[j]-W[j-1])/(vj*x^2)))
    a1=W[d]; ud=W[d-1][1]-a1[1]; U.append(ud); t1=R((W[d-1]-(1+ud*x)*a1)/x^2)
    ok=all(env['u%dk%d'%(d,d+j)]==U[j-1] for j in range(1,d+1)) and all(env['v%dk%d'%(d,d+j)]==V[j] for j in range(d))
    ok=ok and all(env['alk2_%d'%i]==a1[i] for i in range(1,r+1)) and all(env['tauk2_%d'%i]==t1[i] for i in range(r))
    return ok

if len(sys.argv)>=1 and sys.argv[0].find('t2_check')>=0:
    CASES=[(2,2),(2,3),(2,4),(3,3),(3,4),(4,4)]
    print("== (1) symbolic: explicit X, Z0 = README form; descent lines = f1algo descent")
    for (d,e) in CASES:
        print("  (d,e)=(%d,%d):"%(d,e), symbolic_check(d,e), symbolic_descent_check(d,e))
    print("== (2) numerical, self-referential J = prod P(x^{d^t}), level 40")
    set_random_seed(2)
    for (d,e) in CASES:
        for trial in range(3):
            c=[QQ.random_element(num_bound=5,den_bound=3) for _ in range(e)]
            while c[-1]==0 or c[0]==0: c=[QQ.random_element(num_bound=5,den_bound=3) for _ in range(e)]
            N=40
            out=run_file(QQ,d,e,c,N); ud,vd,stop=jfrac_direct(QQ,d,c,N); ref=algoII(QQ,d,c,N)
            if out is None: print("  ",(d,e),c,"file stops; direct stops at",stop); continue
            u,v,AL,TA=out; m=min(len(u),len(ud)); mv=min(len(v),len(vd))
            ok=u[1:m]==ud[1:m] and v[:mv]==vd[:mv]
            al,ta=ref[2],ref[3]; nn=min(len(al),len(AL))
            ok2=all([al[i].numerator()[j]/al[i].denominator()[0] for j in range(e-d+2)]==AL[i] for i in range(nn))
            print("  (d,e)=(%d,%d) c=%s: letters = direct J-fraction up to u_%d, v_%d: %s;  alpha_n = f1algo (n<%d): %s"%(d,e,c,m-1,mv-1,ok,nn,ok2))
    print("== (2') numerical, Jbar = random finite J-fraction (depth 30), J = P(x) Jbar(x^d), level 40")
    for (d,e) in CASES:
        c=[QQ.random_element(num_bound=5,den_bound=3) for _ in range(e)]
        while c[-1]==0 or c[0]==0: c=[QQ.random_element(num_bound=5,den_bound=3) for _ in range(e)]
        M=30; UB=[None]+[QQ.random_element(num_bound=4,den_bound=3) for _ in range(M)]
        VB=[QQ(1)]+[QQ.random_element(num_bound=4,den_bound=3) or QQ(1) for _ in range(M)]
        N=40; prec=2*N+10
        S=PowerSeriesRing(QQ,'y',default_prec=prec); y=S.gen()
        Jb=series_of_jfrac(S,UB,VB,M,prec)
        Pp=1+sum(c[j]*y^(j+1) for j in range(e))
        J=(Pp*Jb(y^d)).add_bigoh(prec)
        ud,vd,stop=jfrac_series(J,N)
        out=run_file(QQ,d,e,c,N,ubar=lambda i:UB[i],vbar=lambda i:VB[i])
        if out is None: print("   (d,e)=(%d,%d): file stops, direct stops at"%(d,e),stop); continue
        u,v,AL,TA=out; m=min(len(u),len(ud)); mv=min(len(v),len(vd))
        print("  (d,e)=(%d,%d): letters = direct up to u_%d, v_%d: %s"%(d,e,m-1,mv-1,u[1:m]==ud[1:m] and v[:mv]==vd[:mv]))
