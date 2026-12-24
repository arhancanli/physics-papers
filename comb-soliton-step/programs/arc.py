# Program 1b. Arclength patches through the fold. Unknown X=(z;U,W), norm |z|+|U|+|W| (l1); G=(l(U-U0)-s; F).  Checked for complex |s|<=h, USED for |s|<=h/2.
import sys, os, json, time, numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import step as S
from step import N,n,K,om,up,conv,l1,lam,blk,toep,polymul,two,EPS,d,f,guard
om2=np.concatenate([om,om])
def trunc3(a,b,c): return conv(conv(a,b)[0],c)[0][:n]
def newton_ext(z,U,t,s=0.):                      # solve G=0 with l(U-Uref)=s, Uref=U start
    Ur=U.copy()
    for it in range(30):
        J=ext(z,U,t); r=S.resid(U,z)[:n]; g=np.concatenate([[ell(t,U-Ur)-s],r,np.conj(r)])
        x=np.linalg.solve(J,g); z=(z-x[0]).real; U=U-x[1:n+1]
        if abs(x[0])+l1(x[1:n+1])<1e-12: return z,U,J
    return None
def ell(t,V,W=None): W=np.conj(V) if W is None else W; return (np.conj(t)@V+t@W)
def ext(z,U,t):
    J=np.zeros((2*n+1,2*n+1),complex); J[0,1:n+1]=np.conj(t); J[0,n+1:]=t; J[1:n+1,0]=-1j*U; J[n+1:,0]=1j*np.conj(U); J[1:,1:]=S.Lmat(U,z,0); return J
def arcpatch(z,U,direction,hs,quiet=True):
    for sh in (0.,.015,-.015,.03,-.03,.06,-.06):
        o=arcpatch1(z,U,direction,hs,quiet,sh)
        if o is not None: o['shift']=sh; return o
    return None
def arcpatch1(z,U,direction,hs,quiet,sh):
    z=float(np.float64(z)); v=np.linalg.solve(S.Lmat(U,z,0),np.concatenate([1j*U,-1j*np.conj(U)]))[:n]; v=v/(2*l1(v)); 
    if np.real(ell(om*direction,v))<0: v=-v
    t=om*v/(2*(om@abs(v)**2)); z0,u0,J=newton_ext(z,U,t); q=np.linalg.solve(J,np.eye(2*n+1,1)[:,0].astype(complex)); z1,u1=float(q[0].real),q[1:n+1]
    g=-(1j*(2*trunc3(u0,u1,np.conj(u1))+trunc3(u1,u1,np.conj(u0)))-1j*z1*u1); q=np.linalg.solve(J,np.concatenate([[0],g,np.conj(g)])); z2,u2=float(q[0].real),q[1:n+1]
    Z=[z0,z1,z2]; Us=[u0,u1,u2]; W=[np.conj(x) for x in Us]; w0=W[0]
    J=ext(z0,u0,t)
    UW,eUW=polymul(Us,W); UU,eUU=polymul(Us,Us); C3,eC3=polymul(UU,W); m3=3*N+1; pad=lambda a: np.concatenate([a,np.zeros(m3-len(a),a.dtype)])
    R=[1j*pad(c) for c in C3]; eR=[pad(np.asarray(e,float)) for e in eC3]
    for i,e in enumerate(eUU):
        for j,q in enumerate(W): eR[i+j]=eR[i+j]+pad(1.01*np.convolve(two(e),two(abs(q)))[len(e)+len(q)-2:])
    for j in range(3):
        R[j][:n]+=lam(K*1.,z0)*Us[j]; eR[j][:n]+=2e-15*abs(lam(K*1.,z0))*abs(Us[j])
        for i in (1,2): R[i+j][:n]+=-1j*Z[i]*Us[j]; eR[i+j][:n]+=1e-15*abs(Z[i]*Us[j])
    R[0][0]+=f; eR[0][0]+=1e-14
    a0=np.array([0,abs(ell(t,u1)-1),abs(ell(t,u2)),0,0,0,0])+1e-13*2*abs(t).sum()
    A=np.linalg.inv(J); aA=abs(A); wE=np.concatenate([[1.],om2]); colA=up(wE@aA); nA=float((colA/wE).max())
    tk=np.arange(N+1,3*N+1); lt=d*tk**2.+z0-0.2; nAA=max(nA,1/(d*(N+1)**2+z0-.2)); Y=[]
    for j in range(7):
        r,e=R[j],eR[j]; g=np.concatenate([[0],r[:n],np.conj(r[:n])]); v_=abs(A@g)+EPS*(aA@abs(g))
        Y.append(up(float(wE@v_)+colA[0]*a0[j]+float(colA[1:n+1]@e[:n]+colA[n+1:]@e[:n])+4*float(((abs(r[n:])+e[n:])/lt).sum())))
    qn=[up(2*(l1(a)+l1(ea))+l1(b)+l1(eb)) for a,ea,b,eb in zip(UW,eUW,UU,eUU)]; un=[l1(x) for x in Us]; qe=[up(2*(2*l1(ea)+l1(eb))) for ea,eb in zip(eUW,eUU)]; zc=[0,abs(z1),abs(z2),0,0]; un5=un+[0,0]
    jn=[max(qn[m]+zc[m],2*un5[m]) for m in range(5)]                 # norms of the delta-coefficients of DG
    ab1=[abs(x) for x in UW]; ab2=[abs(x) for x in UU]
    def absL(k):
        Q1=np.concatenate([ab1[0],np.zeros(8*N)]); Q2=np.concatenate([ab2[0],np.zeros(8*N)]); s1=Q1[abs(k[:,None]-k[None,:])]+Q1[k[:,None]+k[None,:]]; s2=Q2[abs(k[:,None]-k[None,:])]+Q2[k[:,None]+k[None,:]]
        G=np.block([[2*s1,s2],[s2,2*s1]]); ll=abs(lam(k*1.,z0)); G[np.diag_indices(2*len(k))]+=np.concatenate([ll,ll]); return G
    GJ=np.zeros((2*n+1,2*n+1)); GJ[0,1:]=np.concatenate([abs(t),abs(t)]); GJ[1:,0]=np.concatenate([abs(u0),abs(u0)]); GJ[1:,1:]=absL(K)
    E0=abs(A@J-np.eye(2*n+1))+EPS*(aA@GJ)
    B1=np.zeros((2*n+1,2*n+1),complex); B1[1:,1:]=blk(UW[1],UU[1],K,K,0); B1[np.arange(1,2*n+1),np.arange(1,2*n+1)]+=np.concatenate([-1j*z1*np.ones(n),1j*z1*np.ones(n)]); B1[1:n+1,0]=-1j*u1; B1[n+1:,0]=1j*np.conj(u1)
    E1=abs(A@B1)+EPS*(aA@abs(B1))
    CT=abs(blk(UW[0],UU[0],tk,K,0)); CL=abs(blk(UW[0],UU[0],K,tk,0)); lt2=np.concatenate([lt,lt])
    zl0=(wE@E0)/wE; zl0[1:]+=(2/lt2)@CT/om2; zl1=(wE@E1)/wE; ztc=float(((colA[1:]@CL)/2).max())+qn[0]/lt[0]
    del A,aA,E0,E1,B1,CT,CL,GJ,J; guard()
    sect=[]
    for par in (0,1):
        k=K if par==0 else K[1:]; L=S.Lmat(u0,z0,par); m=len(k); Lsh=L if (sh==0 or par==1) else S.Lmat(u0+sh*u1+sh*sh*u2,z0+sh*z1+sh*sh*z2,par); ev,P=np.linalg.eig(Lsh); del Lsh; w=np.concatenate([om[k],om[k]]); P=P/(w@abs(P)); Ri=np.linalg.inv(P); aR,aP=abs(Ri),abs(P)
        eI=float((abs(Ri@P-np.eye(2*m))+EPS*(aR@aP)).sum(0).max()); assert eI<1e-6
        M0=Ri@(L@P); e0=EPS*(aR@(absL(k)@aP)); B=blk(UW[1],UU[1],k,k,par); B[np.diag_indices(2*m)]+=np.concatenate([-1j*z1*np.ones(m),1j*z1*np.ones(m)]); M1=Ri@(B@P); e1=EPS*(aR@(abs(B)@aP))
        T=abs(blk(UW[0],UU[0],tk,k,par)); C=abs(blk(UW[0],UU[0],k,tk,par)); rw=aR.sum(0)
        sect.append(dict(par=par,ev=np.diag(M0).copy(),d1=np.diag(M1).copy(),A0=abs(M0)+e0,A1=abs(M1)+e1,tl=2*(T.sum(0)@aP),aRC=aR@C/2,nR=max(float((rw/w).max()),1.),eI=eI,e0d=np.diag(e0).copy(),e1d=np.diag(e1).copy())); del M0,M1,e0,e1,P,Ri,aR,aP,T,C,L,B; guard()
    for h in hs:
        Y0=up(sum(y*h**j for j,y in enumerate(Y))); hi=sum(jn[m]*h**m for m in range(2,5))+qe[0]+h*qe[1]; Z1=up(max(float((zl0+h*zl1).max())+nAA*hi+h*qn[1]/lt[0],ztc+nAA*(h*jn[1]+hi))); uu=up(un[0]+h*un[1]+h*h*un[2]); a=4*uu+1
        if not quiet: print('h',h,'Y0 %.2e Z1 %.3f nA %.1f z1 %.4f z2 %.4f'%(Y0,Z1,nAA,z1,z2))
        if Z1>=1 or (1-Z1)**2-2*a*1.05*nAA*Y0<=0: continue
        r=up(2*Y0/((1-Z1)+((1-Z1)**2-2*a*1.05*nAA*Y0)**.5)); Rm=min((1-Z1)/(nAA*(a+.08))*.999,.05)
        if not (Y0+Z1*r+nAA*(a*r*r/2+.5*r**3)<=r and Z1+nAA*(a*r+1.5*r*r)<1 and r<.05 and h*abs(z1)+h*h*abs(z2)+Rm<.2): continue
        rho=up(a*r+2*r*r); C0=6*up((uu+r)**2); o=dict(z0=z0,z1=z1,z2=z2,h=h,r=r,R=max(Rm,r),Z1=Z1,nA=nAA); ok=True
        for s in sect:
            pert=up(s['nR']*(hi+rho)/(1-s['eI'])); M=s['A0']+h*s['A1']; dg=np.diag(M).copy(); cen=s['ev']; dre=h*abs(s['d1'].real); dab=h*abs(s['d1']); base=M.sum(0)-dg+s['e0d']+h*s['e1d']; ei=2*s['eI']*M.sum(0); b1=h*(qn[1]+zc[1]); best=None
            for c in (.6,.5,.4,.25):
                Jc=np.where(cen.real>-c)[0]; NJ=np.setdiff1d(np.arange(len(cen)),Jc)
                if len(Jc)>1 or (par_:=s['par'])==1 and len(Jc)!=1: continue
                for Wt in (1.,2.,5.,20.) if len(Jc) else (1.,):
                    inJ=(M[Jc].sum(0) if len(Jc) else np.zeros(len(cen))).copy(); inJ[Jc]-=dg[Jc]; rN=up(base-inJ+Wt*inJ+s['tl']+(1+Wt)*(ei+pert)+b1); bad=np.minimum(cen.real+dre+rN+c,C0-(abs(cen.imag)-dab-rN))
                    if bad[NJ].max()>=0: continue
                    if d*(N+1)**2+z0-.2-C0<=1.001*up(Wt*s['aRC'].sum(0).max()+Wt*s['nR']*b1+(1+Wt)*pert+qn[0]+b1): continue
                    if len(Jc)==0:
                        best=dict(c=c,W=Wt,ev=None,lo=-9.,up=-c) if best is None else best; continue
                    j=Jc[0]; rJ=up((base[j]+s['tl'][j]+b1)/Wt+(1+1/Wt)*(ei[j]+pert))
                    if cen.real[j]-dre[j]-rJ<=-c: continue
                    cand=dict(c=c,W=Wt,ev=[float(cen[j].real),float(cen[j].imag)],lo=float(cen.real[j]-dre[j]-rJ),up=float(cen.real[j]+dre[j]+rJ))
                    if best is None or cand['up']-cand['lo']<best['up']-best['lo']: best=cand
            if best is None:
                if not quiet: print('  spectral fail par',s['par'],'pert %.2e'%pert,'nR',s['nR'],'near',sorted(cen.real)[-3:])
                ok=False; break
            o['even' if s['par']==0 else 'odd']=best
        if ok: o['U']=Us; o['t']=t; o['Z']=Z; return o
    return None
def at(o,s): return o['Z'][0]+s*o['Z'][1]+s*s*o['Z'][2], S.polyeval(o['U'],s)
def glue(ze,Ue,re,o):          # solution within re of (ze,Ue) (norm |z|+2|U|): is it the point s of patch o? returns s-interval or None
    s=float(np.real(ell(o['t'],Ue-o['U'][0]))); es=up(2*0+max(abs(o['t']/om))*re)+1e-13*2*abs(o['t']).sum(); zz,UU=at(o,s); der=abs(o['Z'][1])+2*l1(o['U'][1])+4*abs(s)*(abs(o['Z'][2])+2*l1(o['U'][2]))
    dist=up(abs(ze-zz)+2*l1(Ue-UU)+re+2*es*der+1e-13); return s,es,dist,(abs(s)+es<=o['h']/2 and dist<=o['R'])
if __name__=='__main__':
    # usage: arc.py SWEEPFILE NAME HMAX ZSTOP : start at the last certified point of the sweep, go through the fold, down the other branch to ZSTOP
    q=np.load(sys.argv[1]); name=sys.argv[2]; hm=float(sys.argv[3]); zs=float(sys.argv[4]); t0=time.time()
    ze=float(q['z0'][-1]+q['h'][-1]); Ue=S.polyeval(q['U'][-1],q['h'][-1]); re=float(q['r'][-1]); m=min(len(Ue),n); Ue=np.concatenate([Ue[:m],np.zeros(n-m)]) if len(Ue)!=n else Ue; assert len(q['U'][-1][0])<=n
    dirn=q['U'][-1][1]; dirn=np.concatenate([dirn,np.zeros(n-len(dirn))]); recs=[]; z,U=ze,Ue; h=hm; store=[]; prev=None; sg0=None; log=open('logs/arc_%s.jsonl'%name,'w'); neck=[]
    while True:
        o=arcpatch(z,U,dirn,[h,h/2,h/4,h/8,h/16,h/32,h/64],quiet='-v' in sys.argv)
        if o is None: print('STOP no patch at z',z); break
        s,es,dist,ok=glue(ze,Ue,re,o)
        for tr in range(6):
            if ok or prev is None: break
            z,U=at(prev,prev['h']/2+0.35*o['h']); o=arcpatch(z,U,dirn,[o['h']*q for q in (1,.5,.25,.125)],quiet=True)
            if o is None: break
            s,es,dist,ok=glue(ze,Ue,re,o)
        if o is None: print('STOP recentre'); break
        if not ok: print('STOP glue',s,es,dist,o['R'],o['h']); break
        e=o['even']; o['sign']=-1 if e['up']<0 else (1 if e['lo']>0 else 0); h=o['h']; z1,z2=o['z1'],o['z2']; o['s_in']=s
        if o['sign']==0:
            e2=up(8*o['r']/h**2); e1=up(2*o['r']/h); dp=lambda s: z1+2*z2*s
            o['neck']=dict(curv_ok=bool(2*abs(z2)>e2),d_in=dp(s),d_out=dp(h/2),e1=e1,e2=e2)
        log.write(json.dumps({k:v for k,v in o.items() if k not in('U','t','Z')},default=float)+'\n'); log.flush(); store.append(o); prev=o
        ze,Ue=at(o,h/2); re=o['r']; dirn=o['U'][1]; z,U=at(o,h*0.8 if h*0.8<h else h/2); h=min(hm,2*h)
        if len(store)%25==0: print(len(store),'z %.6f h %.1e r %.1e nA %.1f sign %d'%(ze,o['h'],o['r'],o['nA'],o['sign']),flush=True)
        if o['sign']==1 and ze<zs: break
        if len(store)>1500: print('STOP too many'); break
    sg=[o['sign'] for o in store]; nk=[o for o in store if o['sign']==0]; 
    if nk:
        i=[k for k,x in enumerate(sg) if x==0]; contiguous=i==list(range(i[0],i[-1]+1)); curv=all(o['neck']['curv_ok'] for o in nk) and len({np.sign(o['z2']) for o in nk})==1
        # fold: patch whose derivative changes sign
        best=max(nk,key=lambda o:-abs(o['z1'])); sf=-best['z1']/(2*best['z2']); er=(best['neck']['e1'])/(2*abs(best['z2'])-best['neck']['e2']); zf=best['z0']+sf*best['z1']+sf**2*best['z2']; ez=up(abs(best['z2'])*er**2+best['r'])
        ends=(store[i[0]-1]['sign'] if i[0]>0 else None, store[i[-1]+1]['sign'] if i[-1]+1<len(store) else None)
        print('RESULT arc',name,'patches',len(store),'necks',len(nk),'contiguous',contiguous,'curvature',curv,'signs before/after',ends,'fold z=%.10f +- %.1e (s*=%.2e, h/2=%.2e)'%(zf,ez,sf,best['h']/2),'max r %.1e'%max(o['r'] for o in store),'odd c',min(o['odd']['c'] for o in store),'even c',min(o['even']['c'] for o in store),'end z %.6f'%ze,'%.0fs MB %.0f'%(time.time()-t0,__import__('resource').getrusage(0).ru_maxrss/1e6))
    else: print('RESULT arc',name,'no neck',len(store),sg[-3:],ze)
    np.savez_compressed('data/arc_%s.npz'%name,U=np.array([o['U'] for o in store]),Z=np.array([o['Z'] for o in store]),h=[o['h'] for o in store],r=[o['r'] for o in store],R=[o['R'] for o in store],t=np.array([o['t'] for o in store]),sign=sg)
