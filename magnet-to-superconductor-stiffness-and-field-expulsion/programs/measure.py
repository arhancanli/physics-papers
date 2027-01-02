# The chain of Lemma 4 on two units with a double bond and two phases (explicit electrons, 256 states), temperature T <= T_1.
# One round of weak measurement of the slow part of a mode v*D with Gaussian quadrature, then the unitary exp(iJ). Compared with the terms (a)-(f).
from five import *
rng=np.random.default_rng(8)
def Ent(p): p=p[p>1e-300]; return -(p*np.log(p)).sum()
xs,ws=np.polynomial.hermite_e.hermegauss(7); ws=ws/ws.sum()
def case(even,T,T1,nu,r,A,s_list,control=False):
    n,w2,_=unit16(even); S=Sys(n,2,.2*w2); b=[(0,1,(r,r,r,1,1),A[0],0),(0,1,(r,r,r,1,1),A[1],0)]; b0=[(0,1,(r,r,r,1,1),0,0)]*2
    H=S.H(b).toarray(); E,U=np.linalg.eigh(H); E0=E.min(); p=np.exp(-(E-E0)/T); Z=p.sum(); p/=Z; FA=E0-T*np.log(Z); F0=S.F(b0,T)
    D=[U.conj().T@(d@U) for d in S.D]; u=E[None,:]-E[:,None]; al=nu**2/(nu**2+u**2); half=.5*(p[:,None]+p[None,:])
    lam=np.exp(1j*A[0])+np.exp(1j*A[1]); Del=np.array([[2,-lam],[-np.conj(lam),2]]); Up=np.diag(rng.uniform(.1,.6,2)); P=Del+Up
    v=rng.normal(size=2)+1j*rng.normal(size=2); v/=np.linalg.norm(v); Pi=np.linalg.inv(P); q=1/np.real(v.conj()@Pi@v)   # Q = q v v* <= P
    tQP=q*np.real(v.conj()@Pi@v); mu=q*abs(np.conj(v[0])*D[0]+np.conj(v[1])*D[1])**2*half      # density of tr Q mu(du)
    uu=np.where(abs(u)<1e-9,1e-9,u); ta=lambda t:2/uu*np.tanh(uu/2/t)
    I=lambda g:float((g*mu).sum())
    e_a=I(u*np.tanh(u/2/T)*al**2)/(2*T1**2); e_b=-2/T1*I(al**2); e_d=-I(ta(T)*(1-al**2)); inf=T/T1**2*I(al**2)
    claim=-I(ta(T1))+2*tQP+e_a; rho=np.diag(p).astype(complex); res=[]
    for s in s_list:
        m=s*q/(2*T1**2); L=m**.5*sum(np.conj(v[x])*D[x]*al for x in range(2)); X=[L+L.conj().T,-1j*(L-L.conj().T)]
        ex=[]
        for M in X:
            e,V=np.linalg.eigh(M); ex.append([(V*np.exp(z*e/2-e**2/4))@V.conj().T for z in xs])   # Kraus operator without the factor g(z)^(1/2)
        Bx=[D[x]*(1j*(1-al)/uu) for x in range(2)]; Bx=[np.where(abs(u)<1e-9,0,M) for M in Bx]; tot=0; hh=0; lin=0; ent=0; norm=0
        for i,z1 in enumerate(xs):
            R1=ex[0][i]@rho@ex[0][i]
            for j,z2 in enumerate(xs):
                R=ex[1][j]@R1@ex[1][j]; w=ws[i]*ws[j]; pr=np.trace(R).real; norm+=w*pr; Rn=R/pr
                g=T1*m**.5*(z1+1j*z2)*v; J=sum(np.conj(g[x])*Bx[x] for x in range(2)); J=J+J.conj().T; e,V=np.linalg.eigh(J); W=(V*np.exp(1j*e))@V.conj().T
                KD=sum(np.conj(g[x])*D[x] for x in range(2)); KD=KD+KD.conj().T; Rr=W@Rn@W.conj().T
                en=Ent(np.linalg.eigvalsh(Rn)); tot+=w*pr*(np.trace(Rr@(np.diag(E)-KD)).real-T*en+2*np.real(g.conj()@Pi@g)); hh+=w*pr*(np.diag(Rn).real@E); ent+=w*pr*en
        res.append((s,tot-FA,hh-p@E,T*(Ent(p)-ent),norm))
        check("  inequality for the averaged record, s=%.3f"%s,tot-F0+.5*np.trace(Up).real>-1e-9,"%.4f"%(tot-F0+.5*np.trace(Up).real))
    (sA,tA,hA,iA,_),(s,t,h,i_,nn)=res[:2]; ex=lambda a,b:2*b/s-a/sA     # slope at s -> 0 from two small strengths
    sl=ex(tA,t); h=s*ex(hA,h); i_=s*ex(iA,i_)
    check("  total weight 1",abs(nn-1)<1e-8); check("  (a) energy raised by the measurement",abs(h/s-e_a)<.02*abs(e_a)+1e-6,"%.5f %.5f"%(h/s,e_a))
    check("  (f) information at most 2T tr M C",i_/s<=inf*(1+.02)+1e-9,"%.4f <= %.4f"%(i_/s,inf))
    full=e_a+e_b+e_d+2*tQP+i_/s; check("  sum of (a) to (f)",abs(sl-full)<.02*(abs(e_b)+abs(e_d)),"slope %.4f, sum %.4f"%(sl,full))
    ok=sl<=claim+.01*(abs(e_b)+abs(e_d)); val="slope %.4f, 2 tr QP^-1 - tr Qb' + (a) = %.4f"%(sl,claim)
    check("  result: slope at most 2 tr QP^-1 - tr Qb' + (a)" if not control else "  measurement too strong (T_1 < T): the result is false",ok!=control,val,control=control)
k=0
for even,T,T1,r,A in [(False,.1,.3,.5,(.4,-1.)),(False,.02,.3,.9,(1.2,.9)),(True,.2,.2,.2,(-.8,2.))]:
    print("case version %s T=%.2f T_1=%.2f V_s=%.1f phases %s"%("E" if even else "F",T,T1,r,A)); case(even,T,T1,.5,r,A,(2e-4,1e-4,.3))
print("case with T_1 < T"); case(False,.6,.1,.5,.5,(.4,-1.),(2e-4,1e-4),control=True)
# Lemma 5 on a ring of three with random phases, version F restricted to even units
n7=unit7(); S=Sys([m[:6,:6] for m in n7],3); r=.7; A=rng.uniform(-3,3,3); T=.3; b=[(j,(j+1)%3,(r,r,r,1,1),A[j],0) for j in range(3)]
H=S.H(b).toarray(); E,U=np.linalg.eigh(H); p=np.exp(-(E-E[0])/T); p/=p.sum(); rho=(U*p)@U.conj().T; ev=lambda M:np.trace(rho@M)
Dx=[d.toarray() for d in S.D]; c=np.array([[ev(Dx[x]@(H@Dx[y].conj().T-Dx[y].conj().T@H)-(H@Dx[y].conj().T-Dx[y].conj().T@H)@Dx[x]) for y in range(3)] for x in range(3)])
ph=lambda x,y:A[x] if y==(x+1)%3 else -A[y]
pb=lambda x,y:np.real(np.exp(1j*ph(x,y))*ev(Dx[x].conj().T@Dx[y])); sb=lambda x,y:sum(ev((S.e[x][i]@S.e[y][i]).toarray()).real for i in range(3))
e=max(abs(c[x,x]-sum(pb(x,y)+2*r*sb(x,y) for y in range(3) if y!=x)) for x in range(3)); e2=max(abs(c[x,x]-sum(pb(x,y)+r*sb(x,y) for y in range(3) if y!=x)) for x in range(3))
check("Lemma 5, diagonal c_xx = sum <p + 2 r s>",e<1e-9,"%.1e"%e); check("Lemma 5 with r in place of 2r",e2>1e-2,"%.3f"%e2,control=True)
nb=max(sum(np.real(np.exp(1j*ph(x,y))*c[y,x]) for y in range(3) if y!=x) for x in range(3)); check("Lemma 5, neighbours at most 2z+3r (z=2)",nb<4+3*r,"%.3f <= %.2f"%(nb,4+3*r))
finish()
