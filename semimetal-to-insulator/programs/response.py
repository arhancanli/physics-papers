# Tests of Sections 4 and 5 (floating point; uses the operators of spectra.py): gauge identity and two cuts of Section 4, bounds (4.1), (4.2), (4.5), and the positive-temperature
# bound (5.1).   usage: python3 response.py
import numpy as np, scipy.sparse.linalg as sl, resource
from spectra import Fock, ham, cur, gsv, Tm, cyc
BAD=[]
def need(c,what):
    if not c: BAD.append(what); print('   FAILED:',what)
def torus(L):                    # A-site (n1,n2), B-site x+delta_1 in the same cell; x+delta_2 = B(n1,n2-1), x+delta_3 = B(n1-1,n2)
    A=lambda a,b:2*((a%L)*L+b%L); B=lambda a,b:A(a,b)+1
    return [(A(a,b),B(a,b-(j==1)) if j<2 else B(a-1,b),j,a) for a in range(L) for b in range(L) for j in range(3)]
dl=np.array([[1.,0.],[-.5,.75**.5],[-.5,-.75**.5]])
def par(U,w): D=((U/2-w)**2-2*w*w)**.5; return D,(U/2+(2**.5-1)*w)/D
def honeycomb2(U):
    L=2; bd=torus(L); bonds=[(x,y) for x,y,_,_ in bd]; V=8; F=Fock(V); H=ham(F,Tm(V,bonds),U,4,4); e0,g=gsv(H); g=g/np.linalg.norm(g); N=len(bonds); js=[cur(F,[b],[1.],4,4)@g for b in bonds]; G=g.reshape(70,70)
    sol=[]
    op=sl.LinearOperator(H.shape,matvec=lambda v:H@v-e0*v+g*np.vdot(g,v),dtype=complex)
    for j in js: x,info=sl.cg(op,j,rtol=1e-11,maxiter=4000); need(info==0,'solver'); sol.append(x)
    M=-2*np.array([[np.vdot(a,x).real for x in sol] for a in js])
    for k,(x,y) in enumerate(bonds): K=F.hop(x,y,4)+F.hop(y,x,4); M[k,k]+=(np.vdot(G,K@G)+np.vdot(G,(K@G.T).T)).real
    th=np.random.default_rng(1).standard_normal((V,5)); d=np.array([[th[x]-th[y]] for x,y in bonds])[:,0]; gi=abs(M@d).max()
    chi=lambda m:np.array([float(j==2 and n==m) for _,_,j,n in bd])
    l2=np.array([1.5,-.75**.5]); e=np.array([l2[1],-l2[0]])/3**.5; a=np.array([dl[j]@e for _,_,j,_ in bd]); q=a@M@a; c=9/4*L*L*(chi(0)@M@chi(1)); S=np.array([[-(np.array([dl[j][l] for _,_,j,_ in bd])@M@np.array([dl[j][m] for _,_,j,_ in bd]))/L**2 for m in (0,1)] for l in (0,1)])
    D,C=par(U,3.); bd45=min(108*L*par(U,3*np.exp(k))[1]**2*np.exp(-2*k*(L-1))/par(U,3*np.exp(k))[0] for k in np.linspace(1e-4,.98*np.log(U/(6*(1+2**.5))),60))
    print('  honeycomb 2x2, U=%g: max |M d theta| = %.1e ; e.M.e = %.8f, two cuts = %.8f ; S = %.5f %.5f %.1e ; |S| / bound (4.5) = %.1e'%(U,gi,q,c,S[0,0],S[1,1],S[0,1],abs(S[0,0])/bd45),flush=True)
    need(gi<1e-7 and abs(q-c)<1e-7 and abs(S[0,0]-S[1,1])<1e-7 and abs(S[0,1])<1e-7 and abs(S[0,0])<=bd45,'static term')
    Jg=sum(dl[bd[k][2]][0]*js[k] for k in range(N)); e,Q=[],[Jg/np.linalg.norm(Jg)]; al=[];be=[]
    for _ in range(45):
        r=H@Q[-1]; al.append(np.vdot(Q[-1],r).real)
        for _ in (0,1):
            for u in Q: r=r-np.vdot(u,r)*u
        be.append(np.linalg.norm(r)); 
        if be[-1]<1e-9: break
        Q.append(r/be[-1])
    w,X=np.linalg.eigh(np.diag(al)+np.diag(be[:len(al)-1],1)+np.diag(be[:len(al)-1],-1)); w=w-e0; p0=abs(X[0])**2; junk=p0[p0<1e-20].sum(); m=np.where(p0<1e-20,0,p0)*np.vdot(Jg,Jg).real/L**2      # squared rounding errors: they would be multiplied by e^{2 Delta s}
    r1=max((m*np.exp(-w*s)).sum()/(36*C*C*np.exp(-2*D*s)) for s in np.linspace(0,3,31)); r2=max(2/(3*3**.5)/p*(2*m*(1/w-w/(w*w+p*p))).sum()/(8*3**.5*C*C*p/D**3) for p in (.01,.1,1.,4.,20.))
    print('      (4.1): largest ratio %.4f ; (4.2): largest ratio %.4f (must be <= 1); relative weight dropped as rounding error (each below 1e-20): %.0e'%(r1,r2,junk),flush=True); need(r1<=1 and r2<=1,'(4.1),(4.2)')
def ring6(U,betas):
    V=6; F=Fock(V); bonds=cyc(V); T=Tm(V,bonds); sg=np.array([1. if i%2==0 else -1. for i in range(V)]); E={};J={}
    for a in range(V+1):
        for b in range(V+1):
            E[a,b],X=np.linalg.eigh(ham(F,T,U,a,b).toarray()); J[a,b]=[X.conj().T@(cur(F,[bd],[1.],a,b)@X) for bd in bonds]; E[a,b,'d']=[]
            for x,y in bonds:
                f=lambda n:F.hop(x,y,n)+F.hop(y,x,n); import scipy.sparse as sp
                K=(sp.kron(f(a),sp.identity(len(F.b[b])))+sp.kron(sp.identity(len(F.b[a])),f(b))).tocsr(); E[a,b,'d'].append(np.einsum('ij,ij->j',X.conj(),K@X).real)
    S=[k for k in E if len(k)==2]; em=min(E[k][0] for k in S)
    for beta in betas:
        Z=sum(np.exp(-beta*(E[k]-em)).sum() for k in S); M=np.zeros((V,V)); wt={}; D,C=par(U,2.)
        eps=[f*2*D for f in (-.5,0.,.25,.5,.75,.95)]; low=np.zeros(len(eps))
        for k in S:
            e=E[k]-em; p=np.exp(-beta*e); de=e[None,:]-e[:,None]; pm=p[:,None]; pn=p[None,:]
            with np.errstate(divide='ignore',invalid='ignore'): R=np.where(abs(de)>1e-9,(pm-pn)/de,beta*pm)                   # int_0^beta e^{-(beta-s)Em} e^{-s En} ds
            for i in range(V):
                M[i,i]+=(p*E[k+('d',)][i]).sum()
                for j in range(V): M[i,j]-=(R*(J[k][i]*J[k][j].T)).real.sum()
            tot=abs(sum(s*x for s,x in zip(sg,J[k])))**2*pm
            for h,x in enumerate(eps): low[h]+=tot[de<=x].sum()
        M/=Z; low/=Z; q=sg@M@sg; c=[V*V*sg[i]*sg[j]*M[i,j] for i in range(V) for j in range(V) if i!=j]
        bound=[np.exp(beta*x/2)*4*6*2*C*C*(2*np.exp(-D*beta/2)/(1-np.exp(-D*beta)))**2 for x in eps]
        print('  ring 6, U=%g, beta=%g: uniform field %.7f, all pairs of cuts %.7f to %.7f ; weight below eps / bound (5.1): %s'%(U,beta,q,min(c),max(c),' '.join('%.3f'%(a/b) for a,b in zip(low,bound))),flush=True)
        need(max(abs(x-q) for x in c)<1e-8 and all(a<=b for a,b in zip(low,bound)),'positive temperature')
if __name__=='__main__':
    print('1. T = 0, honeycomb torus with 8 sites'); [honeycomb2(U) for U in (15.,20.,30.)]
    print('2. T > 0, ring of 6 sites, all particle numbers'); [ring6(U,b) for U,b in ((10.,(1.,3.)),(12.,(1.,2.,4.)),(20.,(.5,1.,2.)))]
    print('memory %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); print('RESULT ok' if not BAD else 'RESULT FAILED '+str(BAD))
