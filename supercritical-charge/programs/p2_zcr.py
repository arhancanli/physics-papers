"""Program 2 for the critical charges: no special functions, no Arb. mpmath interval arithmetic (iv), validated Taylor
steps for scalar Riccati equations y_t=a y+p(t)+q(t) y^2, p,q sums of c_j e^{jt}; the two endpoints are carried separately
(comparison principle), so contraction is kept. Outside: P=rG'/G, r=R e^t, P_t=k^2-zeta^2+2 zeta R e^t-P^2, started from the
trap -sqrt(q)-1/2<=P<=-sqrt(q). Inside: u=F/(sG) (k=-1) or G/(sF) then w=F/G (k=+1)."""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import sys
from mpmath import iv
iv.prec=90; ORD=12
AINV=iv.mpf(['137.035998977','137.035999377']); LAM=iv.mpf(['386.15926624','386.15926864'])
def lo(x): return iv.mpf(x.a)
def hi(x): return iv.mpf(x.b)
def tay(a,p,q,t,y,n):
    E={j:iv.exp(j*t) for j in set(p)|set(q)}; P=[];Q=[];f=iv.mpf(1)
    for i in range(n):
        if i: f=f*i
        P.append(sum((c*E[j]*iv.mpf(j)**i for j,c in p.items()),iv.mpf(0))/f); Q.append(sum((c*E[j]*iv.mpf(j)**i for j,c in q.items()),iv.mpf(0))/f)
    Y=[y]; S=[]
    for i in range(n):
        S.append(sum((Y[m]*Y[i-m] for m in range(i+1)),iv.mpf(0)))
        Y.append((a*Y[i]+P[i]+sum((Q[m]*S[i-m] for m in range(i+1)),iv.mpf(0)))/(i+1))
    return Y
def step(a,p,q,t0,t1,y0):
    T=iv.mpf([min(t0,t1),max(t0,t1)]); h=iv.mpf(t1)-iv.mpf(t0); H=iv.mpf([min(0,t1-t0),max(0,t1-t0)])
    f=lambda y: a*y+sum((c*iv.exp(j*T) for j,c in p.items()),iv.mpf(0))+sum((c*iv.exp(j*T) for j,c in q.items()),iv.mpf(0))*y*y
    B=y0+H*f(y0)*iv.mpf([-1,2])
    for _ in range(12):
        N=y0+H*f(B)
        if N.a>B.a and N.b<B.b: break
        B=iv.mpf([min(N.a,B.a),max(N.b,B.b)]); w=(B.b-B.a)/8+iv.mpf(1e-9).b; B=iv.mpf([(B.a-w).a,(B.b+w).b])
    else: raise ArithmeticError('no a priori box')
    Y=tay(a,p,q,iv.mpf(t0),y0,ORD-1); R=tay(a,p,q,T,B,ORD)[ORD]
    s=R
    for i in range(ORD-1,-1,-1): s=s*h+Y[i]
    return s
def flow(a,p,q,t0,t1,y,L):
    """y interval at t0 -> t1; L(y,t) local rate for step choice"""
    A,B=lo(y),hi(y); t=t0; sg=1 if t1>t0 else -1; n=0
    while t!=t1:
        h=min(0.25,0.35/(1+abs(L(float(A.a),t))))
        while True:
            tn=t+sg*h
            if (t1-tn)*sg<=0: tn=t1
            try: A1=step(a,p,q,t,tn,A); B1=step(a,p,q,t,tn,B); break
            except ArithmeticError:
                h/=2
                if h<1e-4: raise
        A,B,t=lo(A1),hi(B1),tn; n+=1
    return iv.mpf([A.a,B.b])
def D(Z,k,model,spec):
    """interval for F_in/G_in-F_out/G_out at R, E=-1; finiteness of all charts proves G has no zero"""
    from math import exp
    z=Z/AINV; c0,c2=(iv.mpf(3)/2,-iv.mpf(1)/2) if model=='ball' else (iv.mpf(1),iv.mpf(0))
    R=iv.mpf(spec[1])*iv.exp(iv.log(Z*iv.mpf(5)/2)/3)/LAM if spec[0]=='A' else iv.mpf(spec[1])/LAM if spec[0]=='F' else iv.mpf(spec[1])
    t0=6.25; q0=k*k-z*z+2*z*R*iv.exp(iv.mpf(t0)); assert q0.a>1
    s=iv.sqrt(q0); P=iv.mpf([(-s-iv.mpf(0.5)).a,(-s).b])
    P=flow(iv.mpf(0),{0:k*k-z*z,1:2*z*R},{0:iv.mpf(-1)},t0,0.0,P,lambda y,t:2*y)
    if k==-1: p={0:2*R-z*c0,2:-z*c2}; q={2:-z*c0,4:-z*c2}
    else: p={0:z*c0,2:z*c2}; q={2:-(2*R-z*c0),4:z*c2}
    s2=iv.exp(iv.mpf(-10)); u0=p[0]/3; e=iv.mpf(1)/1000; U=iv.mpf([(u0-e).a,(u0+e).b]); m=max(abs(U.a),abs(U.b))
    assert (3*e-s2*(abs(p[2])+(abs(q[2])+abs(q[4]))*m*m)-iv.mpf(3)*(u0.b-u0.a)).a>0
    if k==-1: w=flow(iv.mpf(-3),p,q,-5.0,0.0,U,lambda y,t:3)
    else:
        u=flow(iv.mpf(-3),p,q,-5.0,-1.0,U,lambda y,t:3); assert u.a>0
        w=1/(u*iv.exp(iv.mpf(-1)))
        w=flow(iv.mpf(2),{1:2*R-z*c0,3:-z*c2},{1:-z*c0,3:-z*c2},-1.0,0.0,w,lambda y,t:4)
    return w-(P+k)/z
if __name__=='__main__':
    print("START",flush=True); EPS=iv.mpf('0.00001')
    C=[l.split() for l in open(HERE+'/logs/p1_zcr.log') if 'Zcr' in l]
    sys.path.insert(0,HERE)
    NAMES={"ball R=1.2(2.5Z)^1/3 fm":('ball',('A','1.2')),"ball R=9 fm":('ball',('F','9')),"shell R=1.2(2.5Z)^1/3 fm":('shell',('A','1.2')),
      "ball r0=1.228935":('ball',('A','1.228935')),"shell R=0.031":('shell',('N','0.031')),"shell r0=1.228935":('shell',('A','1.228935')),
      "ball R=10 fm":('ball',('F','10')),"ball R=8 fm":('ball',('F','8')),"shell R=9 fm":('shell',('F','9')),"ball R=11 fm":('ball',('F','11')),"shell R=11 fm":('shell',('F','11'))}
    bad=0
    for l in open(HERE+'/logs/p1_zcr.log'):
        if 'Zcr' not in l: continue
        nm=l[:30].strip(); k=-1 if '1s1/2' in l else 1; m=l.split('Zcr =')[1].split()[0]; mod,spec=NAMES[nm]
        a=D(iv.mpf(m)-EPS,k,mod,spec); b=D(iv.mpf(m)+EPS,k,mod,spec); ok=bool(a.a>0 and b.b<0); bad+=not ok
        c=D(iv.mpf(m)+iv.mpf('0.001'),k,mod,spec)     # control: interval shifted by 0.001 must be refused, because D is certified negative already at its left end
        bad+=not c.b<0
        print(f"{nm:30s} k={k:+d} Zcr={m} +-1e-5 confirmed={ok} D-=[{float(a.a):.3e},{float(a.b):.3e}] D+=[{float(b.a):.3e},{float(b.b):.3e}] shifted_refused={bool(c.b<0)}",flush=True)
    print("RESULT failures",bad)
