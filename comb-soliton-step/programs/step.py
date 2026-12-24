# Program 1. Patches [z0-h,z0+h] of the one-pulse branch of the LLE: existence (Newton-Kantorovich in l1) and spectrum (column dominance).
# Floating point with a-priori error terms: every matrix product and convolution carries 2e-12*|..||..| (n<=1300: gamma_n*2sqrt2 < 5e-13), sums are inflated.
# qe: rounding error of the entries of the matrices L_0, L_1 themselves (they are convolutions); it enters through hi.
import numpy as np, sys, json, resource
import os
d=8/225; f=float(os.environ.get('FF','2.8')); EPS=2e-12
N=int(os.environ.get('NN','140')); K=np.arange(N+1); n=N+1
LIMIT=float(os.environ.get('MBMAX','95'))*1e6
def guard():
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>LIMIT: print('STOP memory limit',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6,flush=True); os._exit(3)
om=np.where(K==0,1.,2.)               # weights: norm = sum over all integers k of |v_k|
up=lambda x: x*(1+1e-10)+1e-300
def two(a): return np.concatenate([a[:0:-1],a])          # even sequence k=0..m -> k=-m..m
def conv(a,b):                                            # even*even, one sided result 0..ma+mb, with error
    A,B=two(a),two(b); c=np.convolve(A,B); m=len(a)+len(b)-2
    e=EPS*np.convolve(abs(A),abs(B)).real; return c[m:],e[m:]
def l1(a): return float(abs(a[0])+2*abs(a[1:]).sum())
def toep(q,rows,cols,par):                                # q one-sided even; entry (i,j): q_{|i-j|} +- q_{i+j}
    Q=np.concatenate([q,np.zeros(8*N+8-len(q),q.dtype)])
    A=Q[abs(rows[:,None]-cols[None,:])]; B=Q[rows[:,None]+cols[None,:]]
    C=A+B if par==0 else A-B
    if par==0 and cols[0]==0: C[:,0]=Q[rows]
    return C
def blk(q1,q2,rows,cols,par):                             # [[2i uw, i uu],[-i ww, -2i uw]]; q1=uw, q2=uu (one-sided even), ww=conj
    a=toep(q1,rows,cols,par); b=toep(q2,rows,cols,par)
    a1=toep(np.conj(q1),rows,cols,par); b1=toep(np.conj(q2),rows,cols,par)
    return np.block([[2j*a,1j*b],[-1j*b1,-2j*a1]])
def lam(k,z): return -1-1j*z-1j*d*k*k
def Lmat(u,z,par):
    q1=conv(u,np.conj(u))[0]; q2=conv(u,u)[0]; k=K if par==0 else K[1:]
    L=blk(q1,q2,k,k,par); l=lam(k*1.,z); L[np.diag_indices(2*len(k))]+=np.concatenate([l,np.conj(l)]); return L
def resid(u,z):
    r=conv(conv(u,u)[0],np.conj(u))[0]*1j; r[:n]+=lam(K*1.,z)*u; r[0]+=f; return r
def newton(u,z,it=25):
    for i in range(it):
        r=resid(u,z)[:n]; L=Lmat(u,z,0); s=np.linalg.solve(L,np.concatenate([r,np.conj(r)]))[:n]; u=u-s
        if l1(s)<1e-11: return u,L
    return None,None
def polymul(P,Q):                                         # polynomials in delta with even-sequence coefficients
    m=[None]*(len(P)+len(Q)-1); e=[0.]*len(m)
    for i,p in enumerate(P):
        for j,q in enumerate(Q):
            c,ee=conv(p,q); m[i+j]=c if m[i+j] is None else m[i+j]+c; e[i+j]=e[i+j]+ee
    return m,[x*1.01 for x in e]
def patch(z0,u0,hs,keep=False,quiet=True):
    """returns dict for the largest h in hs that passes, or None"""
    u0,L0=newton(u0,z0)
    if u0 is None: return None
    w0=np.conj(u0); sol=lambda g: np.linalg.solve(L0,np.concatenate([g,np.conj(g)]))[:n]
    u1=sol(1j*u0); t=lambda a,b,c: conv(conv(a,b)[0],c)[0][:n]
    u2=sol(-(1j*(2*t(u0,u1,np.conj(u1))+t(u1,u1,w0))-1j*u1))
    U=[u0,u1,u2]; W=[np.conj(x) for x in U]
    UW,eUW=polymul(U,W); UU,eUU=polymul(U,U); C3,eC3=polymul(UU,W)
    m3=3*N+1; pad=lambda a: np.concatenate([a,np.zeros(m3-len(a),a.dtype)])
    R=[1j*pad(c) for c in C3]; eR=[pad(np.asarray(e,float)) for e in eC3]
    for j in range(3):
        R[j][:n]+=lam(K*1.,z0)*U[j]; eR[j][:n]+=4e-16*abs(lam(K*1.,z0))*abs(U[j])*4
        R[j+1][:n]+=-1j*U[j]
    R[0][0]+=f; eR[0][0]+=1e-14
    # error of UU inside C3: |eUU|*|W|
    for i,e in enumerate(eUU):
        for j,q in enumerate(W): eR[i+j]=eR[i+j]+pad(1.01*np.convolve(two(e),two(abs(q)))[len(e)+len(q)-2:])
    del C3,eC3; A=np.linalg.inv(L0); om2=np.concatenate([om,om]); aA=abs(A)
    colA=up(om2@aA); nA=float((colA/om2).max())           # norm of A_N as operator: max_j sum_i om_i|A_ij|/om_j
    tailk=np.arange(N+1,3*N+1); lt=d*tailk**2.+z0-0.2     # |lam_k(z)|>= d k^2+z, |z-z0|<=0.2
    nAt=1/(d*(N+1)**2+z0-0.2); nAA=max(nA,nAt)
    def Anorm(r,e):
        g=np.concatenate([r[:n],np.conj(r[:n])]); v=abs(A@g)+EPS*(aA@abs(g))
        return up(float(om2@v)+2*float(colA[:n]@e[:n])/1.0+2*2*float(((abs(r[n:])+e[n:])/lt).sum()))
    Y=[Anorm(r,e) for r,e in zip(R,eR)]
    qn=[up(2*(l1(a)+l1(ea))+l1(b)+l1(eb)) for a,ea,b,eb in zip(UW,eUW,UU,eUU)]   # norms of L_m (m-th delta coefficient, multiplication part)
    un=[l1(x) for x in U]; qe=[up(2*(2*l1(ea)+l1(eb))) for ea,eb in zip(eUW,eUU)]
    # Z1
    guard(); ab1=[abs(x) for x in UW]; ab2=[abs(x) for x in UU]
    G0=blk(ab1[0]+0j,ab2[0]+0j,K,K,0); G0=abs(G0); l=abs(lam(K*1.,z0)); G0[np.diag_indices(2*n)]+=np.concatenate([l,l])
    E0=abs(A@L0-np.eye(2*n))+EPS*(aA@G0)
    B1=blk(UW[1],UU[1],K,K,0); B1[np.diag_indices(2*n)]+=np.concatenate([-1j*np.ones(n),1j*np.ones(n)])
    E1=abs(A@B1)+EPS*(aA@abs(B1))
    CT=abs(blk(UW[0],UU[0],tailk,K,0)); CL=abs(blk(UW[0],UU[0],K,tailk,0)); lt2=np.concatenate([lt,lt])
    zl0=(om2@E0)/om2+ (2/lt2)@CT/om2; zl1=(om2@E1)/om2
    ztc=float(((colA@CL)/2).max())+qn[0]/lt[0]
    ub=lambda h: up(un[0]+h*un[1]+h*h*un[2])
    del A,aA,G0,E0,B1,E1,CT,CL; guard()
    # spectrum, both sectors, at z0
    sect=[]
    for par in (0,1):
        k=K if par==0 else K[1:]; L=L0 if par==0 else Lmat(u0,z0,1); m=len(k)
        ev,P=np.linalg.eig(L); w=np.concatenate([om[k],om[k]]); P=P/(w@abs(P)); Ri=np.linalg.inv(P); aR,aP=abs(Ri),abs(P)
        eI=float((abs(Ri@P-np.eye(2*m))+EPS*(aR@aP)).sum(0).max()); assert eI<1e-6
        # absolute bound of the entries: q_{|i-j|}+q_{i+j} in absolute value for both parities
        Q1=np.concatenate([ab1[0],np.zeros(8*N)]); Q2=np.concatenate([ab2[0],np.zeros(8*N)])
        s1=Q1[abs(k[:,None]-k[None,:])]+Q1[k[:,None]+k[None,:]]; s2=Q2[abs(k[:,None]-k[None,:])]+Q2[k[:,None]+k[None,:]]
        G=np.block([[2*s1,s2],[s2,2*s1]]); del s1,s2; ll=abs(lam(k*1.,z0)); G[np.diag_indices(2*m)]+=np.concatenate([ll,ll])
        M0=Ri@(L@P); e0=EPS*(aR@(G@aP)); del G,L; L=None
        B=blk(UW[1],UU[1],k,k,par); B[np.diag_indices(2*m)]+=np.concatenate([-1j*np.ones(m),1j*np.ones(m)])
        M1=Ri@(B@P); e1=EPS*(aR@(abs(B)@aP)); del B
        if keep and par==0: aRC1=aR@abs(blk(UW[1],UU[1],k,tailk,par))/2; aRC1r=aRC1.max(1)*1.0001; aRC1=float(aRC1.sum(0).max())*1.0001; tlp=(abs(blk(UW[1],UU[1],tailk,k,par)).sum(0)@aP)*1.0001
        T=abs(blk(UW[0],UU[0],tailk,k,par)); tl=2*(T.sum(0)@aP); del T      # tail rows of low columns
        C=abs(blk(UW[0],UU[0],k,tailk,par))
        rw=aR.sum(0)                                        # sum_i |Ri_ij|
        nR=float((rw/w).max()); 
        sect.append(dict(par=par,ev=np.diag(M0).copy(),d1=np.diag(M1).copy(),A0=abs(M0)+e0,A1=abs(M1)+e1,tl=tl,aRC=aR@C/2,nR=max(nR,1.),eI=eI,m=m,e0d=np.diag(e0).copy(),e1d=np.diag(e1).copy()))
    del M0,M1,C,P,Ri,aR,aP,L,e0,e1; guard()
    out=None
    for h in hs:
        Y0=up(sum(y*h**j for j,y in enumerate(Y)))
        hi=sum(qn[m]*h**m for m in range(2,5))+qe[0]+h*qe[1]
        Z1=up(max(float((zl0+h*zl1).max())+nAA*hi+h*qn[1]/lt[0]+h*0, ztc+h/lt[0]*1.0001+nAA*(h*qn[1]+hi)))
        uu=ub(h); a2=2*uu*nAA; 
        if not quiet: print('  h',h,'Y0 %.2e Z1 %.3f (z0 %.3f z1 %.1f tail %.3f hi %.2e) nA %.2f r?'%(Y0,Z1,zl0.max(),zl1.max(),ztc,hi,nAA))
        if Z1>=1: continue
        disc=(1-Z1)**2-4*a2*1.05*Y0
        if disc<=0: continue
        r=up(2*Y0/((1-Z1)+disc**.5)); Rm=(1-Z1)/(4*uu*nAA+1.5*nAA*0.05)*0.999
        if not (Y0+Z1*r+nAA*(2*uu*r*r+.5*r**3)<=r and Z1+nAA*(4*uu*r+1.5*r*r)<1 and r<0.05): continue
        Rm=min(Rm,0.05); rho=up(4*uu*r+1.5*r*r+0.5*r*r)      # |L(U)-L(Ubar)| <= rho
        M=up((uu+r)**2); C0=6*M
        res=dict(z0=z0,h=h,r=r,R=max(Rm,r),Z1=Z1,Y0=Y0,nA=nAA,un=uu)
        ok=True
        for s in sect:
            pert=up(s['nR']*(hi+rho)/(1-s['eI']))
            A=s['A0']+h*s['A1']; dg=np.diag(A).copy(); 
            cen=s['ev']; dre=h*abs(s['d1'].real)+h*0; dab=h*abs(s['d1'])
            base=A.sum(0)-dg+s['e0d']+h*s['e1d']; ei=2*s['eI']*A.sum(0)
            tl=s['tl']+0
            best=None
            for c in (0.6,0.5,0.4,0.25,0.12):
                J=np.where(cen.real>-c)[0]; NJ=np.setdiff1d(np.arange(len(cen)),J)
                if s['par']==1 and len(J)!=1: continue
                if s['par']==0 and len(J)>2: continue
                for Wt in ((1.,) if len(J)==0 else (1.,2.,5.,20.,100.)):
                    inJ=A[J].sum(0) if len(J) else np.zeros(len(cen)); 
                    inJ=inJ.copy(); inJ[J]-=dg[J]
                    colN=base-inJ
                    rN=up(colN+Wt*inJ+tl+ (1+Wt)*(ei+pert)+h*qn[1]*0)   # tail part of h L1 is included below
                    # tail rows of h*L1 acting on column P_j (norm 1): <= h*qn[1]
                    rN=rN+up(h*qn[1])
                    bad=np.minimum(cen.real+dre+rN+c, C0-(abs(cen.imag)-dab-rN))     # both >=0 : the disc meets the region Re>=-c, |Im|<=C0
                    if bad[NJ].max()>=0: continue
                    tcol=1.001*up(Wt*(s['aRC'].sum(0).max())+Wt*s['nR']*(h*qn[1])+(1+Wt)*pert+qn[0]+h*qn[1])
                    if d*(N+1)**2+z0-0.2-C0<=tcol: continue
                    if len(J):
                        rJ=up((colN[J]+tl[J]+h*qn[1])/Wt+inJ[J]+(1+1/Wt)*(ei[J]+pert))
                        lo=cen.real[J]-dre[J]-rJ
                        if lo.min()<=-c: continue
                        if len(J)==2 and abs(cen[J[0]]-cen[J[1]])<=2*dab[J].max()+rJ.sum(): continue
                        if (abs(cen[J].imag)+dab[J]+rJ).max()>=C0: continue
                        cand=dict(c=c,W=Wt,crit=[[float(cen[j].real),float(cen[j].imag),float(s['d1'][j].real),float(x)] for j,x in zip(J,rJ)],up=float((cen.real[J]+dre[J]+rJ).max()))
                    else: cand=dict(c=c,W=Wt,crit=[],up=-c)
                    if best is None or (cand['up']<best['up'] if s['par']==0 else c>best['c']): best=cand
            if best is None and not quiet: jj=np.argmax(np.where(cen.real>-c,-9,bad)); print('   spectral fail par',s['par'],'pert %.2e nR %.1f'%(pert,s['nR']),'rho %.1e r %.1e'%(rho,r),'worst rN %.2f at ev'%rN[jj],cen[jj],'base %.2f'%base[jj],'tl %.1e'%tl[jj],'hq %.2f'%(h*qn[1]),'tcol %.1f'%tcol if 'tcol' in dir() else '')
            if best is None: ok=False; res['fail']=s['par']; break
            res['even' if s['par']==0 else 'odd']=best
        if ok:
            out=res; out['U']=U
            if keep: sect[0]['aRC1r']=aRC1r; sect[0]['tlp']=tlp; out['sect']=sect; out['qn']=qn; out['qe']=qe; out['rho']=rho; out['hi']=hi; out['aRC1']=aRC1
            return out
        last=res
    return None
def polyeval(U,t): return U[0]+t*U[1]+t*t*U[2]
if __name__=='__main__':
    import time
    sys.path.insert(0,'.')
    z=float(sys.argv[1]); hs=[float(x) for x in sys.argv[2].split(',')]
    ph=2*np.pi*np.arange(4*N+4)/(4*N+4); p=np.where(ph>np.pi,ph-2*np.pi,ph)
    r=np.roots([1,-2*z,1+z*z,-f*f]); r=min(x.real for x in r if abs(x.imag)<1e-9); bg=f/(1+1j*(z-r))
    th=np.arccos(min(1,np.sqrt(8*z)/(np.pi*f)))
    u=(np.fft.fft(bg+np.sqrt(2*z)*np.exp(1j*th)/np.cosh(p*np.sqrt(z/d)))/(4*N+4))[:n]
    t=time.time(); 
    for h in hs:
        o=patch(z,u,[h],quiet=False); 
        print('z0',z,'h',h, None if o is None else {k:(v if isinstance(v,dict) else round(v,9)) for k,v in o.items() if k!='U'},'%.1fs'%(time.time()-t)); t=time.time()
    if os.environ.get('SAVE') and o is not None: np.savez_compressed(os.environ['SAVE'],U=np.array(o['U']),h=o['h'],r=o['r'],z0=o['z0'],R=o['R'])
    print('MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
