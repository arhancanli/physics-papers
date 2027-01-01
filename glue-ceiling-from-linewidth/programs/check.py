# Random tests of the statements of the paper, each with a control that must fail. numpy only, floating point, k_B = hbar = 1, and pi T = 1:
# |w_n| = |2n+1|, a boson of energy W enters through L(j) = W^2/(W^2+(2j)^2) times its coupling A >= 0.
import numpy as np, sys
SEED,M=int(sys.argv[1]) if len(sys.argv)>1 else 1,int(sys.argv[2]) if len(sys.argv)>2 else 400
g=np.random.default_rng(SEED); N=8; n=np.arange(-N,N); w=abs(2*n+1.); sg=np.sign(2*n+1); I=np.eye(2*N); res=[]
def say(t,ok,ctl,txt): res.append(ok and ctl); print('%-34s %s | control fails as it must: %s | %s'%(t,'OK' if ok else 'FAILED','yes' if ctl else 'NO',txt),flush=True)
def L(W): return W*W/(W*W+4.*(n[:,None]-n[None])**2)
def B(W):                                                     # sum over ALL m of L(n-m) s_n s_m, exact, for each n
    j=np.arange(1,N+1); c=np.concatenate([[0.],np.cumsum(W*W/(W*W+4.*j*j))]); return 1+2*c[((w-1)/2).astype(int)]
top=lambda X:np.linalg.eigvalsh(X)[-1]
def rK(Ws,As):                                                # one band, matrix K of Theorem 1, n,m >= 0
    m=np.arange(N); l=lambda j:sum(a*W*W/(W*W+4.*j*j) for W,a in zip(Ws,As)); K=l(m[:,None]-m[None])+l(m[:,None]+m[None]+1); K[m,m]=[l(2*i+1)-2*sum(l(j) for j in range(1,i+1)) for i in m]
    return top(K/np.sqrt(np.outer(2*m+1,2*m+1)))
sx=np.array([[0,1],[1,0]],complex); sy=np.array([[0,-1j],[1j,0]]); sz=np.diag([1,-1]).astype(complex); cr=lambda *s:g.normal(size=s)+1j*g.normal(size=s)
# 1. pairing weight from the vertices; no inversion, spin-orbit, two orbitals: s = (even-odd)/(even+odd)
U=np.kron(np.eye(2),1j*sy); err=0; big=0; cross=0
def vert(R,tau):                                              # operators O_a(q) with T O_a(q) T^-1 = tau_a O_a(-q), O_a(-q) = O_a(q)^+
    k,p=cr(4),cr(4); k/=np.linalg.norm(k); p/=np.linalg.norm(p); a=[];h=[]
    for t in tau:
        X=cr(4,4); O=X+t*(U@X.conj()@U.conj().T).conj().T; a.append(k.conj()@O@p); h.append((U@k.conj()).conj()@O.conj().T@(U@p.conj()))
    return np.array(a),np.array(h)
for _ in range(M):
    tau=np.array([1,1,1,-1,-1,-1]); a,h=vert(6,tau); C=cr(6,6); S=C@C.conj().T; P=S*(tau[:,None]==tau[None])
    A=[(a[tau==t]@P[np.ix_(tau==t,tau==t)]@a[tau==t].conj()).real for t in (1,-1)]; s=a@P@h/sum(A); err=max(err,abs(s-(A[0]-A[1])/sum(A)),abs(h-tau*a.conj()).max()); big=max(big,abs(s)); cross=max(cross,abs(a@S@h/(a@S@a.conj()).real))
say('1 vertices: |s|<=1',err<1e-9 and big<=1+1e-12,cross>1.001,'error %.1e, largest |s| %.3f; with even-odd cross correlators %.3f'%(err,big,cross))
# 2. Theorem 1(a),(d): K points, scalar gaps (complex s) or spin-degenerate bands with 2x2 gap matrices; elastic scattering; Coulomb
def quat(): q=g.normal(size=4)*g.random(4)**2; return q[0]*np.eye(2)+1j*(q[1]*sx+q[2]*sy+q[3]*sz)
v=dict(a=0,p=0,inst=0,mean=0,d=0); near=0; kk=0
for t in range(M):
    K=g.integers(2,4); d=g.dirichlet(np.ones(K)); c=4 if t%2 else 1; J=g.integers(1,3); Ws=10**g.uniform(-.3,1.3,J); As=np.zeros((J,K,K)); Pm=np.zeros((K*c*2*N,)*2,complex); Dg=np.zeros((K,2*N)); att=t%5==0
    for b in range(J+1):                                      # b = J: elastic scattering
        Lb,Bb=(L(Ws[b]),B(Ws[b])) if b<J else (I,np.ones(2*N))
        for i in range(K):
            for j in range(i,K):
                if c==1: a=g.exponential()*g.random()**2*3; s=1 if att else (g.choice([-1,1]) if t%4 else g.random()**.3*np.exp(2j*np.pi*g.random())); s=s.real if i==j and not att else s; X=np.array([[a*s]])
                else:
                    Q=quat(); Q=Q if i<j else (np.eye(2)*Q[0,0].real if g.random()<.5 else (Q-np.trace(Q)/2*np.eye(2))/1j); a=(np.trace(Q@Q.conj().T)/2).real; X=(1 if att else g.choice([-1,1]))*np.kron(Q,Q.conj())
                for (i1,j1,X1) in ([(i,j,X)] if i==j else [(i,j,X),(j,i,X.conj().T)]):
                    Pm[i1*c*2*N:(i1+1)*c*2*N,j1*c*2*N:(j1+1)*c*2*N]+=np.sqrt(d[i1]*d[j1])*np.kron(X1,Lb); Dg[i1]+=d[j1]*a*Bb
                    if b<J: As[b,i1,j1]+=a
    V=cr(K*c,K*c); V=V@V.conj().T*g.exponential()*.3/K/c; u=(w<2*g.integers(2,N)).astype(float); Cb=np.kron(V*np.sqrt(np.outer(np.repeat(d,c),np.repeat(d,c))),np.outer(u,u))
    Di=np.diag(np.concatenate([np.tile(x,c) for x in Dg])); iw=1/np.sqrt(np.tile(w,K*c)); f=lambda X:top(iw[:,None]*X*iw[None])
    rk=[rK(Ws,As[:,i]@d) for i in range(K)]; r=f(Pm-Di-(0 if att else Cb)); near=max(near,r/max(rk))
    W1=1/np.sqrt(w); one=top(W1[:,None]*sum(a*(L(W)-np.diag(B(W))) for W,a in zip(Ws,As[:,0]@d))*W1[None]); kk=max(kk,abs(one/rk[0]-1))   # full line against the matrix K
    v['a']+=r>max(rk)*(1+1e-9); v['p']+=f(1.3*Pm-Di)>max(rk)*(1+1e-9); v['inst']+=f(Pm-Di+Cb)>max(rk)*(1+1e-9)
    if att and c==1: m=rK(Ws,np.einsum('bij,i,j->b',As,d,d)); v['d']+=r<m*(1-1e-9); v['mean']+=r>m*(1+1e-6)
say('2 Theorem 1(a),(d)',v['a']==0 and v['d']==0 and kk<1e-9,min(v['p'],v['inst'],v['mean'])>0,'%d models, above the ceiling %d, below the average %d, largest quotient %.4f; controls: pairing x1.3 %d, instantaneous attraction %d, average in place of maximum %d'%(M,v['a'],v['d'],near,v['p'],v['inst'],v['mean']))
# 3. Theorem 1(b): free energy of arbitrary configurations (theta, phi), not only small ones
bad=0; ctl=0; mn=9
for t in range(M):
    K=3; d=g.dirichlet(np.ones(K)); W=10**g.uniform(-.3,1.2); A=g.exponential(size=(K,K))*3; A=(A+A.T)/2; s=g.random((K,K))**.2*np.exp(2j*np.pi*g.random((K,K))*(t%2)); s=np.triu(s,1); s=s+s.conj().T+np.diag(g.choice([-1,1],K)) if t%3 else np.ones((K,K))
    rk=np.array([rK([W],[A[i]@d]) for i in range(K)]); q=1/max(rk); A=A*q*g.uniform(.6,1); rk=np.array([rK([W],[A[i]@d]) for i in range(K)])   # all r_k <= 1
    shape=w**-g.uniform(.3,2); th=np.pi*g.random()*shape*(g.random((K,2*N)) if t%2 else np.ones((K,2*N))); ph=2*np.pi*g.random((K,1))*(t%2)+np.zeros((K,2*N)); z=np.sin(th)*np.exp(1j*ph); o=1-np.cos(th)
    def G(x): return 2*d@(o@w)+2*d@((A@d)[:,None]*o)@B(W)-np.einsum('i,j,ij,in,jm,nm->',d,d,A,o*sg,o*sg,L(W))-x*np.einsum('i,j,ij,in,jm,nm->',d,d,A*s,z.conj(),z,L(W)).real
    low=2*d@((1-rk)*(o@w)); bad+=G(1)<low-1e-9; ctl+=G(1.3)<low-1e-9; mn=min(mn,G(1)-low)
say('3 Theorem 1(b), free energy',bad==0,ctl>0,'%d configurations, below the bound %d; pairing x1.3: %d'%(M,bad,ctl))
# 4. comparison: the top vector x is positive and decreasing, hence r grows with every lambda(j)
bad=0; ctl=0
for t in range(M):
    l=np.concatenate([[0.],np.sort(g.exponential(size=2*N)**g.uniform(.5,4))[::-1]]); m=np.arange(N)
    def vec(l): K=l[abs(m[:,None]-m[None])]+l[m[:,None]+m[None]+1]; K[m,m]=[l[2*i+1]-2*l[1:i+1].sum() for i in m]; e,V=np.linalg.eigh(K/np.sqrt(np.outer(2*m+1,2*m+1))); y=V[:,-1]/np.sqrt(2*m+1.); return y*np.sign(y[0])
    x=vec(l); bad+=x.min()<-1e-12 or np.diff(x).max()>1e-10; x=vec(l[g.permutation(2*N+1)]*(np.arange(2*N+1)>0)); ctl+=np.diff(x).max()>1e-10
say('4 comparison lemma',bad==0,ctl>0,'%d sequences, exceptions %d; sequences that do not decrease: %d'%(M,bad,ctl))
# 5. one-temperature recipe: lambda(j) from the linewidth alone (here T = 1), a constant elastic width drops out; rule 1; finite energy
trap=lambda y,x:((y[1:]+y[:-1])*np.diff(x)/2).sum()
f=lambda x:1/(np.exp(np.clip(x,-500,500))+1); C=13.593188; e5=0; e6=0; low=9; c5=9; fe=9; fc=9; wg=np.concatenate([np.linspace(0,60,6001),np.linspace(60,4000,20001)[1:]])
for t in range(40):
    O=g.uniform(1,30,3); a=g.exponential(size=3); Gm=np.pi*sum(x*(2/np.expm1(W)+f(W+wg)+f(W-wg)) for x,W in zip(a,O))+g.exponential()*5
    sig=[2/np.pi*(trap((Gm-Gm[-1])*(y/(wg**2+y*y)),wg))+Gm[-1] for y in np.pi*(2*np.arange(7)+1)]; lam=np.diff(sig)/(2*np.pi); ex=[sum(2*x*W/(W*W+(2*np.pi*j)**2) for x,W in zip(a,O)) for j in range(1,7)]; e5=max(e5,abs(lam/ex-1).max()); e6=max(e6,abs(np.diff(sig)*.5/(2*np.pi)/ex-1).max())
for t in range(M):
    O=g.uniform(.5,40,3) if t%2 else 7.489*np.exp(.1*g.normal(size=3)); a=g.exponential(size=3); r=rK(np.array(O)/np.pi,2*a/O); R=np.pi*(a*np.tanh(O/2)).sum(); low=min(low,R/r/C); c5=min(c5,R/r/C/1.3)
    c=g.uniform(1.5,8); E=max(O)+c; ge=lambda E:np.pi*(a*(f(O+E)+f(O-E)-2*f(O))).sum(); fe=min(fe,ge(E)/(1-4*np.exp(-c))/R); fc=min(fc,ge(min(O))/(1-4*np.exp(-c))/R)
say('5 lambda(j) from the linewidth',e5<2e-5,e6>.4,'relative error %.1e; control: half the linewidth'%e5)
say('6 rule 1 and finite energy',low>1-1e-4 and fe>=1-1e-9,c5<1 and fc<1,'smallest rise/(13.593 r kT) %.5f, pairing x1.3 %.3f; rise up to E over its bound %.3f, bosons above E %.3f'%(low,c5,fe,fc))
print('ALL OK' if all(res) else 'NOT OK'); sys.exit(0 if all(res) else 1)
