# Exact diagonalisation of small tori, floating point: every inequality of the proof, evaluated.  Illustration and protection against slips, no part of the proof.
# No cut-off in the occupation numbers.  Names in brackets refer to the statements of the paper.
import sys, itertools, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
rng=np.random.default_rng(20261223)
def basis(V,N,hc):
    out=[]
    def rec(i,left,cur):
        if i==V-1:
            if hc and left>1: return
            out.append(tuple(cur+[left])); return
        for k in range(0,(min(left,1) if hc else left)+1): rec(i+1,left-k,cur+[k])
    if N<0: return []
    rec(0,N,[]); return out
class S:
    def __init__(s,L,N,hc):
        s.L=L; s.V=int(np.prod(L)); s.N=N; s.b=basis(s.V,N,hc); s.ix={c:i for i,c in enumerate(s.b)}; s.n=np.array(s.b,float).reshape(len(s.b),s.V)
def lower(big,small,x):   # a_x and c_x=|0><1|_x : big (N) -> small (N-1)
    r=[];c=[];va=[];vc=[]
    for j,cf in enumerate(big.b):
        k=cf[x]
        if k==0: continue
        t=list(cf); t[x]-=1; i=small.ix.get(tuple(t))
        if i is None: continue
        r.append(i);c.append(j);va.append(np.sqrt(k));vc.append(1. if k==1 else 0.)
    sh=(len(small.b),len(big.b)); return sp.csr_matrix((va,(r,c)),shape=sh),sp.csr_matrix((vc,(r,c)),shape=sh)
def main(L,Nmax,Us):
    
    d=len(L); V=int(np.prod(L)); sites=list(itertools.product(*[range(l) for l in L])); six={s:i for i,s in enumerate(sites)}
    X=np.array(sites,float); ps=[tuple(2*np.pi*k/l for k,l in zip(q,L)) for q in itertools.product(*[range(l) for l in L])]; P=np.array(ps)
    nb=[[six[tuple((c+(1 if i==j else 0))%L[i] for i,c in enumerate(s))] for j in range(d)] for s in sites]
    ph=np.exp(1j*P@X.T)/np.sqrt(V)       # ph[p,x]: a_p^*=sum e^{ipx} a_x^*/sqrt V
    C=np.cos(P).mean(1); w=(np.sin(P)**2).sum(1); w[w<1e-20]=0
    global RT,RA; RT=[];RA=[]
    def chk(name,lhs,rhs,scale=1.0):   # lhs<=rhs expected
        r=(lhs-rhs)/max(scale,abs(rhs),1e-300); worst[name]=max(worst.get(name,-9e9),r); 
        if r>1e-8: BAD.append(name); print('VIOLATION',name,lhs,rhs,'L',L,'N',N,'U',U,flush=True)
    for U in Us:
        hc=np.isinf(U); sec={}; 
        for N in range(0,Nmax+2): sec[N]=S(L,N,hc)
        A={N:[lower(sec[N],sec[N-1],x) for x in range(V)] for N in range(1,Nmax+2)}
        H={};E={};ev={}
        for N in range(0,Nmax+2):
            D=len(sec[N].b); h=sp.csr_matrix((D,D))
            if N>=1:
                for x in range(V):
                    for y in nb[x]: t=A[N][x][0].T@A[N][y][0]; h=h-t-t.T
            if not hc: h=h+sp.diags((U/2)*(sec[N].n*(sec[N].n-1)).sum(1))
            H[N]=h.tocsr()
            if D==0: E[N]=np.inf; ev[N]=(np.zeros(0),np.zeros((0,0))); continue
            if D<=3700: e,v=np.linalg.eigh(H[N].toarray()); ev[N]=(e,v); E[N]=e[0]
            else: E[N]=sla.eigsh(H[N],k=1,which='SA',tol=1e-13)[0][0]
        for N in range(1,Nmax+1):
            chk('convexity 2E_N<=E+ + E-',2*E[N],E[N-1]+E[N+1])
            e,v=ev[N]; psi=v[:,0]; psi=psi*np.sign(psi.sum()); assert psi.min()>-1e-10
            n=sec[N].n; rho=N/V; q2=psi**2; pk=[float((q2[:,None]*(n==k)).sum()/V) for k in range(N+1)]+[0,0]; z=pk[0]-pk[1]; k2=float((q2[:,None]*n*(n-1)/2).sum()/V)
            k2f=lambda m:m*(m-1)/2; mum,mup=E[N]-E[N-1],E[N+1]-E[N]
            ax=[A[N][x][0]@psi for x in range(V)]; cx=[A[N][x][1]@psi for x in range(V)]
            up=[A[N+1][x][0].T@psi for x in range(V)]; cup=[A[N+1][x][1].T@psi for x in range(V)]
            axm=np.array(ax);cxm=np.array(cx);upm=np.array(up);cupm=np.array(cup)
            ap=ph.conj()@axm; cp=ph.conj()@cxm; aps=ph@upm; cps=ph@cupm     # vectors a_p psi, c_p psi, a_p^* psi, c_p^* psi
            gam=(abs(ap)**2).sum(1); B=(abs(cp)**2).sum(1); Yc=(cp.conj()*ap).sum(1); Y=Yc.real; assert abs(Yc.imag).max()<1e-9
            kap=(abs(ap-cp)**2).sum(1)
            G=np.mean([ax[x]@ax[y] for x in range(V) for y in nb[x]]); T1=np.mean([cx[x]@ax[y] for x in range(V) for y in nb[x]])
            chk('norm c_p^* psi = B+z',abs((abs(cps)**2).sum(1)-(B+z)).max(),1e-10); chk('<a_p c_p^*>=Y+z',abs((cps.conj()*aps).sum(1)-(Y+z)).max(),1e-10)
            # two-copy resolvent, all pairs (p',p)
            em,vm=ev[N-1]; Wm=abs(ap@vm)**2; Wm=np.abs(ap@vm.conj())**2
            if N+1 in ev:
                ee,vv=ev[N+1]; Wp=abs(aps@vv)**2; R=1/np.maximum(ee[:,None]+em[None,:]-2*E[N],1e-13); Q2=(Wp@R)@Wm.T; Q=np.diag(Q2).copy()
            else:
                Q2=None; Q=np.zeros(V); cls={}
                for p in range(V):
                    key=(round(C[p],9),round(w[p],9))
                    if w[p]==0: continue
                    if key in cls: Q[p]=cls[key]; continue
                    tot=0; phi=aps[p]; proj={}
                    for b in range(len(em)):
                        if Wm[p,b]<1e-13: continue
                        k=round(em[b],9)
                        if k not in proj:
                            op=H[N+1]+sp.identity(H[N+1].shape[0])*(em[b]-2*E[N]); s,info=sla.cg(op,phi,rtol=1e-10,maxiter=5000); assert info==0; proj[k]=(phi.conj()@s).real
                        tot+=Wm[p,b]*proj[k]
                    Q[p]=tot; cls[key]=tot
            nz=[p for p in range(V) if (p!=0 if Q2 is not None else w[p]>0)]
            chk('(3.6) uniform twist',(w[nz]*Q[nz]).sum()/V,d/4*G,1e-3)
            # direct excitation energies and M_p
            for mu in (mum,mup,(mum+mup)/2):
                for p in range(V):
                    u=((cps[p].conj()@(H[N+1]@cps[p])).real-(E[N]+mu)*(B[p]+z)); vv_=((cp[p].conj()@(H[N-1]@cp[p])).real-(E[N]-mu)*B[p]); chk('u>=0',-u,0); chk('v>=0',-vv_,0)
                    if p==0:
                        chk('gap: M_0 >= Delta B_0',(E[N+1]+E[N-1]-2*E[N])*B[0],u+vv_)
                        dg=lambda m:(m==0)*1.-(m==1)*1.
                        DD=np.mean([(q2*dg(n[:,x])*dg(n[:,y])).sum() for x in range(V) for y in nb[x]])
                        # sqrt2|2><1|_x a_y  mean, and E_x E_y^* mean, from matrices
                        E1=[A[N][x][0].copy() for x in range(V)]
                        f=[]; g2=[]
                        for x in range(V):
                            # vector sqrt2|1><2|_x psi
                            t=psi*(n[:,x]==2); sx=A[N][x][0]@t
                            for y in nb[x]: f.append(sx@ax[y])
                        T2=np.mean(f); EE=0.
                        if N>=2 and not hc:
                            EE=np.mean([ (lambda s1:(psi@s1))(ee_apply(sec[N],psi,x,y)) for x in range(V) for y in nb[x]])
                    M=-mu*z+2*d*(2*T1+T2)-2*d*C[p]*(DD+EE); chk('M_p formula',abs(M-(u+vv_)),1e-9)
                    ab=[abs(DD),EE,G]
                    zeta=max((1-2*rho)**2-4*G*G-9*k2,1-4*rho); chk('zeta<=<DD>',zeta,DD)
                    Mb=-mu*z+4*d*G-2*d*C[p]*zeta
                    if C[p]>=0: chk('M_p bound (C>=0)',M,Mb)
                    if p in nz and z>=0:
                        chk('(4.3) response, |0><1|',Y[p]**2*(Y[p]+z)**2/(M*(B[p]+z)) if M>1e-12 else 0,Q[p])
                    if p in nz and z>=0 and Q[p]>1e-9: RT.append(Y[p]**2*(Y[p]+z)**2/(M*(B[p]+z))/Q[p])
                    if p in nz and not hc and Q[p]>1e-9: RA.append(gam[p]**2*(gam[p]+1)/(2*d*(1-C[p])-2*d-mu+2*U*rho)/Q[p])
                    Ma=2*d*(1-C[p])-2*d-mu+(0 if hc else 2*U*rho)
                    if p in nz and not hc: chk('(4.5) response, a',gam[p]**2*(gam[p]+1)/Ma,Q[p])
                    if p in nz and z>=0 and C[p]>0 and w[p]>0:
                        for _ in range(60):
                            e_=C[p]*rng.random()**2+1e-6; nu=max(1.,e_)*(1+10**rng.uniform(-3,2)) if rng.random()<.5 else e_*(1+10**rng.uniform(-3,3)); lam=10**rng.uniform(-3,.3); be=nu*rng.random()**3*.999+1e-12
                            for MM in (M,Mb):
                                k=2*np.sqrt(be*lam*w[p]/MM); l=2*nu-2*np.sqrt((nu-e_)*(nu-be)); chk('(6.1) one mode, |0><1|',e_*gam[p]-lam*w[p]*Q[p]-nu*kap[p],be*z+max(l-k*z,0)**2/(4*k))
                                if not hc:
                                    k=2*np.sqrt(be*lam*w[p]/Ma); chk('(6.4) one mode, a',e_*gam[p]-lam*w[p]*Q[p],be+max(e_+be-k,0)**2/(4*k))
            chk('gamma=2Y-B+kappa',abs(gam-(2*Y-B+kap)).max(),1e-10); chk('leak sum',kap.sum()/V,2*k2+1e-13)
            NN=np.mean([(q2*n[:,x]*n[:,y]).sum() for x in range(V) for y in nb[x]]); chk('Lemma 5.1, neighbours',rho**2-G**2,NN)
            for y in range(1,V): chk('Lemma 5.1, all pairs',rho**2-(ax[0]@ax[y])**2,(q2*n[:,0]*n[:,y]).sum())
            chk('Lemma 5.3, G',rho*(1-rho),G)
            if not hc and rho<=1: chk('Lemma 5.3, U k_2',U*k2,2*d*(G-rho*(1-rho)))
            for N1 in range(0,N): r1=N1/V; chk('Lemma 5.4',-mum/(2*d),(G-r1*(1-r1))/(rho-r1))
            chk('z range',1-2*rho,z); chk('z range up',z,1-2*rho+3*k2); chk('gamma_Q<=gamma_0',gam.max(),gam[0]); chk('Y_Q<=Y_0',Y.max(),Y[0])
            # the final inequality as a finite sum over the modes of this torus, both operators
            if rho<=.5+1e-12:
                y=(G-rho*(1-rho))/rho**2; kb=0 if hc else 2*d*y*rho**2/U; bb=min((G-(n1/V)*(1-n1/V))/(rho-n1/V) for n1 in range(N))
                for _ in range(400):
                    e0=rng.random(); c0=1-e0; lam=10**rng.uniform(-3,.3)/d; nu=e0*(1+10**rng.uniform(-3,2)); zt=max((1-2*rho)**2-4*G*G-9*kb,1-4*rho); zs=[1-2*rho,1-2*rho+3*kb]
                    for win in ((True,False) if not hc else (True,)):
                        tot=0; cor=0
                        for p in range(1,V):
                            e_=C[p]-c0
                            if e_<=0: continue
                            if w[p]==0: cor+=e_*gam[p]/V; continue
                            best=np.inf
                            for be in (np.logspace(-3,0,12)*nu*.999 if win else np.logspace(-3,2,12)*e_):
                                Mx=2*d*(bb*zs[1]+2*G-C[p]*zt) if win else 2*d*(-C[p]+bb)+2*U*rho; k=2*np.sqrt(be*lam*w[p]/Mx); l=2*nu-2*np.sqrt((nu-e_)*(nu-be)) if win else e_+be
                                best=min(best,max(be*zz+max(l-k*zz,0)**2/(4*k) for zz in (zs if win else [1.])))
                            tot+=best/V
                        chk('(6.5) finite sum' if win else '(6.6) finite sum',G*(1-d*lam/4)-c0*rho-(2*nu*kb if win else 0)-tot,e0*gam[0]/V+cor)
            if Q2 is not None:   # twist with a plane wave of any momentum q, and the second claim of Lemma 4.2
                pix={tuple(np.round(np.mod(pp,2*np.pi)*np.array(L)/(2*np.pi)).astype(int)%np.array(L)):i for i,pp in enumerate(ps)}
                for q in range(1,V):
                    tot=0; kq=np.round(P[q]*np.array(L)/(2*np.pi)).astype(int)
                    for p in range(V):
                        kp=np.round(P[p]*np.array(L)/(2*np.pi)).astype(int); r=pix[tuple((kp+kq)%np.array(L))]
                        s=(np.sin(P[q]/2)*np.sin(P[p]+P[q]/2)).sum(); tot+=8*s*s*(Q2[r,p] if s*s>1e-20 else 0)
                    chk('twist with momentum q',tot,2*G*V*(1-C[q])*2*d/4)
                    u0=((cps[0].conj()@(H[N+1]@cps[0])).real-(E[N]+mum)*(B[0]+z)); vq=((cp[q].conj()@(H[N-1]@cp[q])).real-(E[N]-mum)*B[q]); den=u0*B[q]+vq*(B[0]+z)
                    if den>1e-10: chk('Lemma 4.2, second claim',(Y[0]+z)**2*Y[q]**2/den,Q2[0,q])
def ee_apply(s,psi,x,y):   # E_x E_y^* psi, E=sqrt2|2><0| , E^*=sqrt2|0><2|
    out=np.zeros(len(psi))
    for j,cf in enumerate(s.b):
        if cf[y]==2 and cf[x]==0 and x!=y: t=list(cf); t[y]=0; t[x]=2; out[s.ix[tuple(t)]]+=2*psi[j]
    return out
worst={}; BAD=[]
for L,Nm,Us in (((6,),4,(.001,1,8,22,100,1e5,np.inf)),((3,3),4,(.05,1,8,22,100,np.inf)),((2,2,2),4,(.05,8,22,100,np.inf))):
    main(L,Nm,[float(u) for u in Us]); print('torus','x'.join(map(str,L)),'up to',Nm,'particles, U =',*Us,': largest (lower bound)/Q_p: operator |0><1| %.4f, operator a %.4f'%(max(RT),max(RA)),flush=True)
for k,v in worst.items(): print('  %-34s largest relative excess %.1e'%(k,v))
print('violations:',len(BAD)); print('RESULT exact','OK' if not BAD else 'FAIL')
