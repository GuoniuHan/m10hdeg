# t2_structure.sage -- structure of the state and ghost letters (goals 2, 3 of task2.md)
#  S1  det identity  det[T_n(alpha_{n+1}, x^2 tau_{n+1}), (alpha_n, x^2 tau_n)] = w_n x^2 P,  w_n = v_{dn} + tau_n(0),
#      product formula w_n = vbar_n w_{n-1}/(v_{dn-d}...v_{dn-1})   (numerical; proved in t2_general.tex)
#  S2  gcd(alpha_n, tau_n) = gcd(P(x), Bbar_n(x^d))
#  S3  can (alpha_{n-1}, tau_{n-1}) be recovered from the letters and (alpha_n, tau_n) without P?  (Jacobian rank)
#  S4  ghost letters: J-fraction of -tau_n/alpha_n has exactly r steps?  = letters dn+1..dn+r of R_n = P Abar_n(x^d)/Bbar_n(x^d)?
#  S5  frequency of vanishing ghost v's over GF(p), self-referential case
import sys, os, itertools
HD=''
load(HD+'t2_check.sage')

def polys(F,AL,TA):
    R=PolynomialRing(F,'x'); return [R(a) for a in AL],[R(t) for t in TA]

def convergents(F,u,v,N):
    R=PolynomialRing(F,'x'); x=R.gen()
    A=[R(0),R(v[0])]; B=[R(1),1+u[1]*x]   # index n -> A[n] = A_n  (A_0=0,B_0=1)
    for n in range(2,N+1):
        A.append((1+u[n]*x)*A[n-1]-v[n-1]*x^2*A[n-2]); B.append((1+u[n]*x)*B[n-1]-v[n-1]*x^2*B[n-2])
    return A,B

def ghosts(F,al,ta,r):
    """J-fraction letters of -tau/alpha: [v'_0,...], [u'_1,...]; stops at a zero v' or after r+1 steps"""
    S=PowerSeriesRing(F,'y',default_prec=2*r+6); y=S.gen()
    R=al.parent()
    g=(-S(ta.list()))/S(al.list()); g=g.add_bigoh(2*r+4)
    U=[None]; V=[]
    for k in range(r+1):
        if g[0]==0:
            V.append(F(0)) if all(g[i]==0 for i in range(g.prec())) else V.append(None); break
        V.append(g[0]); h=V[-1]/g; U.append(h[1]); g=(1+U[-1]*y-h).shift(-2)
    return U,V

if sys.argv[0].find('t2_structure')>=0:
    set_random_seed(5)
    print("== S1, S2: det identity, product formula, gcd(alpha_n,tau_n)=gcd(P,Bbar_n(x^d)) (self-referential, random P over Q, n<=12)")
    for (d,e) in [(2,2),(2,3),(2,4),(3,3),(3,4),(3,5),(4,4),(4,6)]:
        r=e-d+1
        if not os.path.exists(HD+'t2_recurrence_d%d_e%d.txt'%(d,e)): continue
        c=[QQ.random_element(num_bound=5,den_bound=3) for _ in range(e)]
        while c[-1]==0 or c[0]==0: c=[QQ.random_element(num_bound=5,den_bound=3) for _ in range(e)]
        N=d*13; u,v,AL,TA=run_file(QQ,d,e,c,N)
        R=PolynomialRing(QQ,'x'); x=R.gen(); P=1+sum(c[j]*x^(j+1) for j in range(e))
        al,ta=polys(QQ,AL,TA)
        ok1=True; ok2=True; ok3=True; w=[]
        A,B=convergents(QQ,u,v,d*12+1)
        for n in range(0,12):
            T=matrix(R,[[1,0],[0,1]])
            for j in range(d*n+1,d*n+d+1): T=T*matrix(R,[[1+u[j]*x,1],[-v[j-1]*x^2,0]])
            col=T*vector(R,[al[n+1],x^2*ta[n+1]])
            wn=v[d*n]+ta[n][0]; w.append(wn)
            ok1=ok1 and matrix(R,[[col[0],al[n]],[col[1],x^2*ta[n]]]).det()==wn*x^2*P
            if n>=1: ok2=ok2 and wn==v[n]*w[n-1]/prod(v[d*n-d:d*n])
            if n>=1: ok3=ok3 and gcd(al[n],ta[n])==gcd(P,B[n](x^d))
        print("  (d,e)=(%d,%d): det identity %s, product formula %s, gcd %s"%(d,e,ok1,ok2,ok3))

    print("== S3: Jacobian test: are (alpha_{n-1},tau_{n-1}) determined by the outputs of block n-1 (and its inputs other than alpha_{n-2},tau_{n-2},alpha_{n-1},tau_{n-1})?")
    for (d,e) in [(2,2),(2,3),(2,4),(3,3),(3,4),(4,4)]:
        r=e-d+1; pre,post=load_rec(d,e)
        st=['alk0_%d'%i for i in range(1,r+1)]+['tauk0_%d'%i for i in range(r)]+['alk1_%d'%i for i in range(1,r+1)]+['tauk1_%d'%i for i in range(r)]
        Rg=PolynomialRing(QQ,st); K=Rg.fraction_field()
        env={nm:K(Rg(nm)) for nm in st}
        for j in range(1,d+1): env['u%dk%d'%(d,j)]=K(QQ.random_element(num_bound=9,den_bound=5))
        for j in range(d): env['v%dk%d'%(d,j)]=K(QQ.random_element(num_bound=9,den_bound=5) or 1)
        env['baruk2']=K(QQ.random_element(num_bound=9,den_bound=5)); env['barvk1']=K(QQ.random_element(num_bound=9,den_bound=5) or 1)
        env=run_lines(K,pre+post,env)
        outs=['v%dk%d'%(d,d)]+['u%dk%d'%(d,j) for j in range(d+1,2*d+1)]+['v%dk%d'%(d,j) for j in range(d+1,2*d)]
        outs+=['alk2_%d'%i for i in range(1,r+1)]+['tauk2_%d'%i for i in range(r)]
        Jm=matrix(K,[[env[o].derivative(Rg(s)) for s in st] for o in outs])
        pt={Rg(s):QQ.random_element(num_bound=9,den_bound=5) for s in st}
        Jn=matrix(QQ,[[f.numerator().subs(pt)/f.denominator().subs(pt) for f in row] for row in Jm.rows()])
        ker=Jn.right_kernel().basis_matrix()
        # recoverable state coordinates = those st[i] (i >= 2r: alpha_{n-1},tau_{n-1}) with zero column in kernel
        proj=ker.matrix_from_columns(range(2*r,4*r)) if ker.nrows()>0 else matrix(QQ,0,2*r)
        print("  (d,e)=(%d,%d) r=%d: #outputs %d, #state 4r=%d, rank %d, kernel dim %d, rank of kernel on (alpha_{n-1},tau_{n-1}) %d"%(d,e,r,len(outs),4*r,Jn.rank(),ker.nrows(),proj.rank()))
    print("== S4: ghost letters of -tau_n/alpha_n (r steps?) and letters dn+1..dn+r of R_n = P Abar_n(x^d)/Bbar_n(x^d)")
    for (d,e) in [(2,2),(2,3),(2,4),(3,3),(3,4),(4,4)]:
        r=e-d+1
        c=[QQ.random_element(num_bound=5,den_bound=3) for _ in range(e)]
        while c[-1]==0 or c[0]==0: c=[QQ.random_element(num_bound=5,den_bound=3) for _ in range(e)]
        N=d*9; u,v,AL,TA=run_file(QQ,d,e,c,N); al,ta=polys(QQ,AL,TA)
        R=PolynomialRing(QQ,'x'); x=R.gen(); P=1+sum(c[j]*x^(j+1) for j in range(e))
        A,B=convergents(QQ,u,v,d*8+1)
        okn=True; okR=True; okE=True
        for n in range(1,7):
            U1,V1=ghosts(QQ,al[n],ta[n],r)
            okn=okn and len(V1)==r+1 and all(V1[i]!=0 for i in range(r)) and V1[r]==0 and V1[r] is not None
            prec=2*(d*n+r)+6
            S=PowerSeriesRing(QQ,'y',default_prec=prec); y=S.gen()
            Rn=(S((P*A[n](x^d)).list())/S(B[n](x^d).list())).add_bigoh(prec)
            ur,vr,stop=jfrac_series(Rn,d*n+r+1)
            okR1=ur[1:d*n+1]==u[1:d*n+1] and vr[:d*n]==v[:d*n] and ur[d*n+1:d*n+r+1]==U1[1:r+1] and vr[d*n:d*n+r]==V1[:r] and stop==d*n+r
            if not okR1: print("     failure: c=%s n=%d ghosts V'=%s, R_n letters v_{dn..}=%s, stop=%s, alpha_n=%s, tau_n=%s"%(c,n,V1,vr[d*n:],stop,al[n],ta[n]))
            okR=okR and okR1
            # continuing the Euclid descent of block n-1 for r more steps gives the ghosts of block n
        print("  (d,e)=(%d,%d): -tau/alpha has a normal J-fraction of exactly r=%d steps (n=1..6): %s; ghost letters = letters of R_n, R_n terminates at level dn+r: %s"%(d,e,r,okn,okR))
    print("== S5: vanishing ghost v's, self-referential over GF(31), 300 random classes (c_1..c_e), c_e != 0; blocks n=1..15")
    for (d,e) in [(2,2),(2,3),(2,4),(3,3),(3,4),(4,4)]:
        r=e-d+1; F=GF(31); stat={'classes':0,'stop<15 blocks':0,'blocks':0,'blocks with a zero ghost v':0}; where={}
        for trial in range(300):
            cc=[F.random_element() for _ in range(e)]
            while cc[-1]==0: cc=[F.random_element() for _ in range(e)]
            stat['classes']+=1
            out=run_file(F,d,e,cc,d*16)
            if out is None: stat['stop<15 blocks']+=1; continue
            u,v,AL,TA=out; al,ta=polys(F,AL,TA)
            for n in range(1,16):
                stat['blocks']+=1
                U1,V1=ghosts(F,al[n],ta[n],r)
                if not(len(V1)==r+1 and all(V1[i]!=0 for i in range(r)) and V1[r]==0):
                    stat['blocks with a zero ghost v']+=1
                    j=min([i for i in range(len(V1)) if V1[i]==0 or V1[i] is None]+[len(V1)])
                    g=gcd(al[n],ta[n]).degree()
                    where[(j,g)]=where.get((j,g),0)+1
        print("  (d,e)=(%d,%d):"%(d,e),stat," (index j of the first zero ghost v'_j, deg gcd(alpha_n,tau_n)) ->",where)
