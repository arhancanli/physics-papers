"""Set two, program 3, written separately from set one. Floating point, no part of a proof.
Lemma 3.2 with the state phi of Lemma 5.1, and Theorem 2.2, attacked by an ascent over the state w (superpositions of particle numbers) AND the field A, with the
analytic gradient (checked against a difference quotient at the start of each ascent).
R_1 = m^2 sum_b |v_x-e^{iA}v_y|^2/N_b / (w(H_mu(A))-E(0)+excess of phi) <= 1;
R_2 = sum_b |..|^2 / (K (w(H_mu(A))-E(0)+eps)) <= 1, K = 4 n_1/m^2+32 D/(U n_1), D = degree of the graph (the text has D = 6).
Control that must fail: 10 m^2 in the place of m^2, for A = 0 on the cube and w = the vacuum plus .15 times the state of one particle with the signs (-1)^x (no random numbers)."""
import itertools, resource, sys, time
import numpy as np, scipy.sparse as sp
from scipy.optimize import minimize
rng = np.random.default_rng(1); tries = 5; t0 = time.time(); R1 = R2 = 0; control = None
def fock(n,Nm):
    st=[c for N in range(Nm+1) for c in ([tuple(np.diff([-1]+list(q)+[N+n-1])-1) for q in itertools.combinations(range(N+n-1),n-1)])]
    ix={s:i for i,s in enumerate(st)}; d=np.array(st,float); a=[]
    for x in range(n):
        r,c,v=[],[],[]
        for j,s in enumerate(st):
            if s[x]: t=list(s); t[x]-=1; r.append(ix[tuple(t)]); c.append(j); v.append(np.sqrt(s[x]))
        a.append(sp.csr_matrix((v,(r,c)),shape=(len(st),)*2))
    return d,a
tor3=[(3*i+j,3*((i+1)%3)+j) for i in range(3) for j in range(3)]+[(3*i+j,3*i+(j+1)%3) for i in range(3) for j in range(3)]
G={'ring4':(4,[(0,1),(1,2),(2,3),(3,0)],2),'cube':(8,[(x,x^(1<<k)) for x in range(8) for k in range(3) if not x>>k&1],3),'ring3':(3,[(0,1),(1,2),(2,0)],2)}
for g, U, mu, Nm in [('ring3', .1, -1.9, 9), ('ring3', 21., -1., 6), ('ring4', 1., -1., 7), ('ring4', 21., -1., 5), ('ring4', 21., 14., 6), ('cube', .1, -2.985, 3), ('cube', 21., -1., 3)]:
    n,bonds,D=G[g]; d,a=fock(n,Nm); T=[a[x].T@a[y] for x,y in bonds]; diag=(U/2*d*(d-1)-mu*d).sum(1)
    def Hv(A,w): 
        o=diag*w
        for q,t in zip(A,T): o=o-np.exp(1j*q)*(t@w)-np.exp(-1j*q)*(t.T@w)
        return o
    H0=np.diag(diag)-sum((t+t.T).toarray() for t in T); Ntot=d.sum(1); E0=np.inf
    for N in range(Nm+1):
        k=np.nonzero(Ntot==N)[0]; e,v=np.linalg.eigh(H0[np.ix_(k,k)])
        if e[0]<E0: E0=e[0]; NN=N; psi=np.zeros(len(diag)); psi[k]=v[:,0]
    del H0
    a0=sum(psi@(a[x].T@(a[y]@psi)) for x in range(n) for y in range(n))/n; rho=NN/n; m=.5*np.sqrt(a0/n); eps=U*rho/a0
    pp=sum(a[x]@psi for x in range(n)); pp/=np.linalg.norm(pp); phi=(psi+pp)/2**.5; nphi=(phi**2)@d; exphi=np.real(np.vdot(phi,Hv(np.zeros(len(bonds)),phi)))-E0
    assert exphi<=eps+1e-9 and abs(phi@(a[0]@phi)-m)<1e-9 and nphi.max()<=rho+1e-9 and rho<=1+(D+mu)/U
    C2=D*(1+(2*D+mu)/U)+(U/2+D+mu)**2/U; K1=np.sqrt(8*C2/U); K=4*K1/m**2+32*D/(U*K1); dim=len(diag); X=np.array([b[0] for b in bonds]); Y=np.array([b[1] for b in bonds])
    def ratio(z,mode,sg=-1):
        w=z[:dim]+1j*z[dim:2*dim]; A=z[2*dim:]; nn=np.vdot(w,w).real; w=w/nn**.5
        aw=[q@w for q in a]; v=np.array([np.vdot(w,q) for q in aw]); nx=(abs(w)**2)@d; hw=Hv(A,w); ex=np.vdot(w,hw).real-E0+(exphi if mode==0 else eps)
        ph=np.exp(1j*A); Dv=v[X]-ph*v[Y]
        if mode==0: Nb=nx[X]+nx[Y]+nphi[X]+nphi[Y]; q=m**2*abs(Dv)**2/Nb; num=q.sum()
        else: num=(abs(Dv)**2).sum()/K; Nb=None
        R=num/ex
        # gradient with respect to conj(w): d num = sum_b c_b 2Re(conj(Dv) dDv) - q/Nb dNb
        c=(m**2/Nb if mode==0 else np.full(len(bonds),1/K)); gv=np.zeros(n,complex); np.add.at(gv,X,c*Dv); np.add.at(gv,Y,-c*np.conj(ph)*Dv)   # d num = 2 Re sum conj(gv) dv
        gw=np.zeros(dim,complex)
        for x in range(n): gw+=np.conj(gv[x])*aw[x]+gv[x]*(a[x].T@w)
        if mode==0:
            gn=np.zeros(n); np.add.at(gn,X,-q/Nb); np.add.at(gn,Y,-q/Nb); gw+=(d@gn)*w
        gw=(gw-R*hw)/ex; gw-=np.vdot(w,gw)*w; gw=2*gw/nn**.5
        dA=np.array([2*np.imag(np.exp(1j*q_)*np.vdot(w,t@w)) for q_,t in zip(A,T)]); gA=(2*np.real(c*np.conj(Dv)*(-1j*ph*v[Y]))-R*dA)/ex
        return sg*R,sg*np.concatenate([gw.real,gw.imag,gA])
    if g == 'cube' and U < 1:
        w1 = np.zeros(dim); w1[Ntot == 0] = 1; w1[Ntot == 1] = .15*(d[Ntot == 1]@np.array([(-1.)**bin(x).count('1') for x in range(8)]))
        control = 1+10*ratio(np.concatenate([w1, 0*w1, np.zeros(len(bonds))]), 0)[0]
    out=[]
    for mode in (0,1):
        bst=0
        for t in range(tries):
            A=rng.uniform(-np.pi,np.pi,len(bonds))*(t%3)/2; w=(phi+rng.normal(size=dim)*.3*(t%4)/dim**.5) if t%2 else rng.normal(size=dim)*np.exp(-.5*Ntot)
            z=np.concatenate([w,.1*rng.normal(size=dim)/dim**.5,A])
            if t==0:
                e=rng.normal(size=len(z)); h=1e-5; fd=(ratio(z+h*e,mode)[0]-ratio(z-h*e,mode)[0])/2/h; assert abs(fd-ratio(z,mode)[1]@e)<1e-5*(1+abs(fd)),(fd,ratio(z,mode)[1]@e)
            r=minimize(ratio,z,args=(mode,),jac=True,method='L-BFGS-B',options={'maxiter':200}); bst=max(bst,-r.fun)
        out.append(bst)
    R1 = max(R1, out[0]); R2 = max(R2, out[1])
    print(f'{g:6s} U {U:5.1f} mu {mu:6.2f}: N {NN}, m {m:.4f}, eps {eps:.4f} (excess of phi {exphi:.4f}); largest R_1 {out[0]:.4f}, R_2 {out[1]:.5f}', flush=True)
print(f'control: with 10 m^2 the margin, divided by the left side, is {control:+.3f} (must be < 0)')
for k, v in (('two_states', R1), ('theorem', R2), ('control_factor', control)):
    print('VALUE', k, f'{v:.4f}')
ok = R1 <= 1 and R2 <= 1 and control < -.2
print('RESULT', 'PASS' if ok else 'FAIL', 'seconds', round(time.time()-t0), 'MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//(2**20 if sys.platform == 'darwin' else 2**10))
sys.exit(0 if ok else 1)
