"""Program 1 for Proposition A.6.  Upper bounds for J(eta) (upper sums on a mesh in p, double precision, safety factor 1+1e-9)
and the certificate F >= s eta rho(1-rho) (eta is called tau in the paper), s=1/25 (exact rational arithmetic, Bernstein coefficients of polynomials in rho).
usage: python3 certificate_1.py [control]     control: s=1/20 and a J(2/3) that is too small; both must be refused"""
import numpy as np, sys
from fractions import Fraction as Fr
def J(eta,n=240,m=3):
    h=np.pi/n; q=np.arange(n)*h; lo=1-np.cos(q)                      # 1-cos is increasing: value at the lower end
    s2=np.minimum(np.sin(q)**2,np.sin(q+h)**2); s2[-1]=0.            # sin^2 on a cell: minimum at an end
    tot=0.
    for i in range(n):                                               # i<=j<=k
        jj,kk=np.triu_indices(n-i); jj=jj+i; kk=kk+i
        A=eta-(lo[i]+lo[jj]+lo[kk])/3; ok=A>0
        jj,kk,A=jj[ok],kk[ok],A[ok]
        near=((i<m)|(i>=n-m))&((jj<m)|(jj>=n-m))&((kk<m)|(kk>=n-m))  # cubes at the zeros of w are treated separately
        jj,kk,A=jj[~near],kk[~near],A[~near]
        mult=np.where((jj==i)&(kk==i),1,np.where((jj==i)|(kk==jj),3,6))
        tot+=np.sum(mult*A**1.5/np.sqrt(s2[i]+s2[jj]+s2[kk]))
    tot*=(h/np.pi)**3
    d=m*h; cub=(3*np.pi/4)*d*d/np.pi**3*(d/np.sin(d))                # int over [0,d]^3 of w^{-1/2}, w>=(sin d/d)^2|p|^2
    for c in range(4):                                               # c components near pi
        A=eta-c*(1+np.cos(d))/3
        if A>0: tot+=[1,3,3,1][c]*A**1.5*cub
    return tot*(1+1e-9)
JJ = {Fr(2,3): Fr(309,10000), Fr(4,5): Fr(567,10000), Fr(9,10): Fr(823,10000)}   # the numbers in the paper
def certificate(s0, JJ, show=True):
    # polynomials in x (list of coefficients); first row: x=u, rho=4u^2/15 (u^2=(3/2)eta, eta=5rho/2), J<=J(2/3) u^5
    def mul(a,b):
        r=[Fr(0)]*(len(a)+len(b)-1)
        for i,p in enumerate(a):
            for j,q in enumerate(b): r[i+j]+=p*q
        return r
    def add(*L): return [sum((l[i] for l in L if i<len(l)),Fr(0)) for i in range(max(map(len,L)))]
    def sc(k,a): return [Fr(k)*c for c in a]
    def F(r,eta,JP,chi,kind,G):
        zb=add([Fr(1)],sc(-2,r))
        GoverR=add([Fr(1)],sc(-1,r)) if G=='low' else [Fr(1)]
        g=mul(r,GoverR); f=mul(zb,GoverR)
        if kind=='s': M=add([Fr(8)],sc(-12,g),sc(6,f))
        elif kind=='i+': M=add(sc(12,g),sc(-6,mul(add([Fr(1)],sc(-1,eta)),add([Fr(1)],sc(-4,r)))),sc(6,f))   # rho<=1/4
        else: M=add(sc(12,g),sc(-6,add([Fr(1)],sc(-4,r))),sc(6,f))                                            # rho>=1/4
        return add(mul(eta,r),sc(-1,r),g,sc(-1/(4*chi*chi),mul(g,M)),sc(-Fr(2,3)*chi,JP),sc(-s0,mul(eta,mul(r,add([Fr(1)],sc(-1,r))))))
    def bern(p,a,b):                                                 # Bernstein coefficients of p on [a,b]
        n=len(p)-1; q=[Fr(0)]*(n+1)
        from math import comb
        for i,c in enumerate(p):                                     # p(a+(b-a)t)
            for k in range(i+1): q[k]+=c*comb(i,k)*a**(i-k)*(b-a)**k
        return [sum(Fr(comb(k,i),comb(n,i))*q[i] for i in range(k+1)) for k in range(n+1)]
    def pos(p,a,b,depth=0):
        if min(bern(p,a,b))>0: return 1
        if depth>18: return -10**9
        m=(a+b)/2; return pos(p,a,m,depth+1)+pos(p,m,b,depth+1)
    X=[Fr(0),Fr(1)]; rows=[(Fr(0),Fr(6,25),'c',Fr(17,5),'i+'),(Fr(6,25),Fr(1,4),Fr(2,3),Fr(14,5),'i+'),(Fr(1,4),Fr(17,50),Fr(2,3),Fr(3),'i-'),(Fr(17,50),Fr(39,100),Fr(2,3),Fr(33,10),'s'),(Fr(39,100),Fr(43,100),Fr(4,5),Fr(13,5),'s'),(Fr(43,100),Fr(1,2),Fr(9,10),Fr(23,10),'s')]
    allok=True
    for a,b,eta,chi,kind in rows:
        for G in (('low',) if kind=='s' else ('low','high')):
            if eta=='c':
                r=[Fr(0),Fr(0),Fr(4,15)]; p=F(r,sc(Fr(5,2),r),[Fr(0)]*5+[JJ[Fr(2,3)]],chi,kind,G); 
                assert p[:4]==[0]*4; p=p[4:]; lo,hi=Fr(0),Fr(949,1000); assert hi*hi>=Fr(15,4)*b and Fr(5,2)*b<=Fr(2,3)
            else: p=F(X,[eta],[JJ[eta]],chi,kind,G); lo,hi=a,b
            k=pos(p,lo,hi); m=min(sum(float(c)*t**i for i,c in enumerate(p)) for t in np.linspace(float(lo),float(hi),400)); allok&=k>0
            if show: print('rho in [%s,%s] eta=%s chi=%s zeta-bound %s, G end %s: positive %s (%d pieces, smallest value on a grid %.5f)'%(a,b,'5rho/2' if eta=='c' else eta,chi,kind,G,k>0,k,m))
    return allok
if __name__ == "__main__":
    if sys.argv[1:] == ['control']:
        a = certificate(Fr(1,20), JJ, False); b = Fr(3000,100000) >= Fr(J(2/3))
        print('s = 1/20: ' + ('accepted, WRONG' if a else 'refused')); print('J(2/3) <= 0.0300: ' + ('accepted, WRONG' if b else 'refused'))
        good = not a and not b; print('RESULT CONTROLS REFUSED' if good else 'RESULT FAIL'); sys.exit(0 if good else 1)
    ok = True
    for eta in JJ:
        x = J(float(eta) * (1 + 1e-15)); good = Fr(x) <= JJ[eta]; ok &= good; print('J(%s) <= %.6f, used in the paper: %s, %s' % (eta, x, float(JJ[eta]), 'ok' if good else 'BAD'), flush=True)
    ok &= certificate(Fr(1,25), JJ)
    print('RESULT PASS' if ok else 'RESULT FAIL'); sys.exit(0 if ok else 1)
