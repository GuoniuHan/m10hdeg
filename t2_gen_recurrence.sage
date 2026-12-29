# t2_gen_recurrence.sage -- general Algorithm II (deg P = e >= d) run SYMBOLICALLY, block formulas saved once.
#
# Usage:  sage t2_gen_recurrence.sage d e      ->  writes t2_recurrence_d<d>_e<e>.txt
#
# Notation (README.md):  r = e-d+1 >= 1,  Y_n = (P Abar_n(x^d), Bbar_n(x^d)) = alpha_n Pi_{dn} + x^2 tau_n Pi_{dn-1}.
# The file describes block n = k+1 (k >= 0), which computes the letters of levels dk+d .. dk+2d
# (v_{dk+d}, u_{dk+d+1}, v_{dk+d+1}, ..., v_{dk+2d-1}, u_{dk+2d}) and alpha_{k+2}, tau_{k+2}.
#
# INPUTS (all generic symbols):
#   u<d>k<j> = u_{dk+j} (1<=j<=d),  v<d>k<j> = v_{dk+j} (0<=j<=d-1)       letters of the previous block
#   baruk2 = ubar_{k+2},  barvk1 = vbar_{k+1}
#   alk0_i, tauk0_i : coefficients of alpha_k = 1 + sum alk0_i x^i (i=1..r), tau_k = sum tauk0_i x^i (i=0..r-1)
#   alk1_i, tauk1_i : the same for alpha_{k+1}, tau_{k+1}
# AUXILIARY lines:  X<i>  = [x^i] X,   Zr<i> = [x^i] Z0   (X, Z0 as in README, Z0 = -R[2]/x^2),
#   computed by the explicit form of g_n (Theorem "block" in t2_general.tex):
#     X  = (1 + ubar x^d) alpha_{k+1} + rho x^2 Q_{d-1},     Z0 = -(1 + ubar x^d) tau_{k+1} + rho Q_d,
#     rho = vbar_{k+1} / (v_{dk} v_{dk+1} ... v_{dk+d-1}),
#     Q_m = v_{dk} B_{m-1,dk+1} alpha_k + B_{m,dk} tau_k ,  B_{m,s} = continuant of b_{s+1..s+m}, a_{s+2..s+m};
#   then the descent (Euclid of X/Z):  W0 = X, W1 = Z0/v_{dk+d}, W_{j-1} = (1+u x) W_j - v x^2 W_{j+1};
#   W<j>_<i> = [x^i] W_j.
# OUTPUTS:  v<d>k<d>, u<d>k<d+1>, v<d>k<d+1>, ..., u<d>k<2d>,  alk2_i, tauk2_i  (alpha_{k+2}, tau_{k+2}).
# No c_j occurs: P enters only through the initial block.
# INITIAL BLOCK (k = -1, i.e. n = 0): skip every line before the marker '# descent' and put
#     X = 1 + ubar_1 x^d  (X<d> = baruk2 = ubar_1, other X<i> = 0 for i >= 1),  Zr<i> = vbar_0 c_i (c_0 = 1);
#   then the descent lines give v_0, u_1, v_1, ..., u_d (named v<d>k<d>, u<d>k<d+1>, ...) and alpha_1, tau_1.
#   Self-referential case: ubar_1 = u_1 = -c_1, vbar_0 = v_0 = 1.
import sys

def gen(d,e):
    r=e-d+1; assert d>=2 and r>=1
    U=['u%dk%d'%(d,j) for j in range(1,d+1)]
    V=['v%dk%d'%(d,j) for j in range(0,d)]
    A0=['alk0_%d'%i for i in range(1,r+1)]; T0=['tauk0_%d'%i for i in range(r)]
    A1=['alk1_%d'%i for i in range(1,r+1)]; T1=['tauk1_%d'%i for i in range(r)]
    inputs=U+V+['baruk2','barvk1']+A0+T0+A1+T1
    Xn=['X%d'%i for i in range(1,d+r+1)]; Zn=['Zr%d'%i for i in range(e+1)]
    # descent names
    Wn=[]
    for j in range(1,d+1):
        Wn+=['W%d_%d'%(j,i) for i in range(1,d+r-j+1)]
    outs=['v%dk%d'%(d,d)]+['u%dk%d'%(d,j) for j in range(d+1,2*d+1)]+['v%dk%d'%(d,j) for j in range(d+1,2*d)]
    outs+=['alk2_%d'%i for i in range(1,r+1)]+['tauk2_%d'%i for i in range(r)]
    allnames=inputs+Xn+Zn+Wn+outs
    Rg=PolynomialRing(QQ,allnames); K=Rg.fraction_field(); S={n:K(Rg(n)) for n in allnames}
    Rx=PolynomialRing(K,'x'); x=Rx.gen()
    u=lambda j: S['u%dk%d'%(d,j)]; v=lambda j: S['v%dk%d'%(d,j)]     # j relative to dk
    b=lambda j: 1+u(j)*x; a=lambda j: -v(j-1)*x^2
    def B(m,s):      # continuant of b_{s+1..s+m}, links a_{s+2..s+m}  (s relative to dk)
        if m<0: return Rx(0)
        if m==0: return Rx(1)
        P0,P1=Rx(1),b(s+1)
        for t in range(2,m+1): P0,P1=P1,b(s+t)*P1+a(s+t)*P0
        return P1
    al0=1+sum(S[A0[i-1]]*x^i for i in range(1,r+1)); ta0=sum(S[T0[i]]*x^i for i in range(r))
    al1=1+sum(S[A1[i-1]]*x^i for i in range(1,r+1)); ta1=sum(S[T1[i]]*x^i for i in range(r))
    ub,vb=S['baruk2'],S['barvk1']
    rho=vb/prod(v(j) for j in range(d))
    Q=lambda m: v(0)*B(m-1,1)*al0+B(m,0)*ta0
    X=(1+ub*x^d)*al1+rho*x^2*Q(d-1)
    Z0=-(1+ub*x^d)*ta1+rho*Q(d)
    assert X.degree()<=d+r and Z0.degree()<=e and X[0]==1
    lines=[]
    def emit(name,val):
        val=K(val)
        lines.append('%s = %s'%(name,str(val)))
        return S[name]
    for i in range(1,d+r+1): emit('X%d'%i,X[i])
    for i in range(e+1): emit('Zr%d'%i,Z0[i])
    lines.append('# descent')
    Xs=1+sum(S['X%d'%i]*x^i for i in range(1,d+r+1))
    Zs=sum(S['Zr%d'%i]*x^i for i in range(e+1))
    vd=emit('v%dk%d'%(d,d),Zs[0])
    W=[Xs]
    W1=1+sum(S['W1_%d'%i]*x^i for i in range(1,d+r))
    for i in range(1,d+r): emit('W1_%d'%i,Zs[i]/vd)
    W.append(W1)
    for j in range(1,d):
        uj=emit('u%dk%d'%(d,d+j),W[j-1][1]-W[j][1])
        vj=emit('v%dk%d'%(d,d+j),W[j][2]+uj*W[j][1]-W[j-1][2])
        nxt=((1+uj*x)*W[j]-W[j-1])
        # [x^0],[x^1],[x^2] of nxt vanish resp. equal v by the choice of u, v (symbols here)
        Wj=1
        for i in range(1,d+r-j):
            emit('W%d_%d'%(j+1,i),nxt[i+2]/vj); Wj+=S['W%d_%d'%(j+1,i)]*x^i
        W.append(Wj)
    al2=W[d]
    ud=emit('u%dk%d'%(d,2*d),W[d-1][1]-al2[1])
    for i in range(1,r+1): emit('alk2_%d'%i,al2[i])
    ta2=(W[d-1]-(1+ud*x)*al2)
    # [x^0],[x^1] of ta2 vanish by the choice of u_{dk+2d}
    for i in range(r): emit('tauk2_%d'%i,ta2[i+2])
    return lines

if len(sys.argv)>=3 and sys.argv[0].find('t2_gen_recurrence')>=0:
    d=int(sys.argv[1]); e=int(sys.argv[2])
    lines=gen(d,e)
    fn='t2_recurrence_d%d_e%d.txt'%(d,e)
    with open(fn,'w') as f:
        f.write('d= %d ; e= %d ; r= %d   (block n=k+1 of the general Algorithm II; see t2_gen_recurrence.sage)\n'%(d,e,e-d+1))
        f.write('# inputs: u%dk1..u%dk%d, v%dk0..v%dk%d, baruk2, barvk1, alk0_*, tauk0_*, alk1_*, tauk1_*\n'%(d,d,d,d,d,d-1))
        f.write('# initial block (k=-1): skip to "# descent", X = 1 + baruk2 x^%d, Zr<i> = barvk1*c<i> (c0=1)\n'%d)
        for ln in lines: f.write(ln+'\n')
    print("wrote",fn,len(lines),"lines; max line length",max(len(l) for l in lines))
