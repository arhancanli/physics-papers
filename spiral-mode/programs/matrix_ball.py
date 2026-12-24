"""Program 1: the matrix M(omega0) of the rotated kernel on the nodes alpha = k/invh, |alpha| <= A, and its derivative in omega,
in double precision together with a proved bound for the operator norm of (stored matrix - exact finite sum).
python matrix_ball.py OUTNAME A invh na theta threads COLUMNS.log [..more column logs]
All transcendental functions, Gauss nodes, orbits, orbit integrals and coefficients come from ball arithmetic (Arb, 106 bits) and are rounded to double once
(error at most 2u, u=2^-53, plus the radius, which is asserted to be below 1e-18). Products and sums in double precision are bounded a priori:
|fl(sum of n products)-exact| <= gamma_(n+2) * sum of the absolute values, for every order of summation."""
import sys, os, re, json, time, ctypes, resource
import numpy as np
from flint import arb, acb, arb_mat, fmpq, ctx
ctx.prec=106
out,A,ih,na,ths,nth=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5],int(sys.argv[6]); logs=sys.argv[7:]
TOL=float(os.environ.get('TOL','2e-10')); WSCALE=arb(os.environ.get('WSCALE','1')); OMRE,OMIM=os.environ.get('OMRE','0.878886'),os.environ.get('OMIM','0.127205'); AMAX=arb('2.1'); u_=2.**-53; here=os.path.dirname(os.path.abspath(__file__))
P=ctypes.POINTER(ctypes.c_double); ptr=lambda v:v.ctypes.data_as(P); so=os.path.join(os.path.dirname(os.path.abspath(out)),'acc_%d.so'%os.getpid())
if os.system(os.environ.get('CC','cc')+' -O3 -march=native -ffp-contract=off -shared -fPIC -pthread -o %s %s'%(so,os.path.join(here,'acc.c'))): sys.exit('compiler')
lib=ctypes.CDLL(so); os.remove(so); t0=time.time(); pi=arb.pi(); I=acb(0,1)
RMAX=[0.]
def dbl(xs):          # midpoints as doubles, radii recorded
    r=max(float(x.rad()) for x in xs); RMAX[0]=max(RMAX[0],r); return [float(x) for x in xs]
def cpl(zs): return np.array(dbl([z.real for z in zs]))+1j*np.array(dbl([z.imag for z in zs]))
def table(args,mults,add=None):   # e^{i(m x + add)}: complex array [mults, args]
    T=np.empty((len(mults),len(args)),complex)
    for j,m in enumerate(mults):
        sc=[(x*m).sin_cos() for x in args] if add is None else [(x*m+e).sin_cos() for x,e in zip(args,add)]
        T[j].real=dbl([v[1] for v in sc]); T[j].imag=dbl([v[0] for v in sc])
    return T
# --- constants
om=acb(arb(OMRE),arb(OMIM)); aom=abs(om); argo=om.arg(); th=arb(ths); g=7; J=A*ih; n=2*J+1; kk=np.arange(-2*J,2*J+1); omd=complex(float(OMRE),float(OMIM))
Kf=[abs((acb(arb(5)/4,arb(k)/(2*ih))).gamma()/(acb(arb(7)/4,arb(k)/(2*ih))).gamma())**2/2 for k in range(J+1)]
sKh=np.array(dbl([v.sqrt() for v in Kf])); sK=np.concatenate([sKh[:0:-1],sKh]); Kh=np.array(dbl(Kf)); K0=float(Kf[0])*(1+1e-14)
C0pi=2*pi/((arb(7)/2).exp()*(2*pi/7).sqrt()/2*(arb(2)/7)**(arb(7)/2)*(arb(7)/2).gamma())
pk=[(I*pi*(2*k+1)/4).exp() for k in range(4)]; phik=[pi*(2*k+1)/4 for k in range(4)]; phip=2*pi-argo; phim=pi-argo
for f in phik+[phip,phim]: assert f>th and f<th+2*pi
def dec(phi):         # 2 pi e^{-eta(phi-theta)}/(1-e^{-2 pi eta}), eta=k/ih; entry eta=0 is set to 0 (handled separately)
    r=[]
    for k in kk:
        if k==0: r.append(arb(0)); continue
        e=arb(int(k))/ih; r.append(2*pi*(-e*(phi-th)).exp()/(1-(-2*pi*e).exp()) if k>0 else -2*pi*(e*(2*pi-phi+th)).exp()/(1-(2*pi*e).exp()))
    return np.array(dbl(r))
dp,dm=dec(phip),dec(phim); dk=np.array([dec(f) for f in phik]); eta=kk/ih; BAS=np.concatenate([1j*dk,-eta*dk]); aeta=np.abs(eta); z=2*J   # index of eta=0
# --- column data of the ellipse covering: sup |chi_u|, sup |a sin u|, sup |Delta_u| on |Im u|<=0.13
cols=[]; sa=1.05*(1.06+1/1.06)/2
for fn in logs:
    for l in open(fn):
        if l.startswith('COL'):
            f=l.split(); c,nc=int(f[1]),int(f[2]); assert 'ok True' in l; cols.append((1.05-sa+2*sa*c/nc-1e-9,1.05-sa+2*sa*(c+1)/nc+1e-9,float(f[f.index('J')+1]),float(f[f.index('yu')+1]),float(f[f.index('th')+1])))
def strip(a): v=[c[2:] for c in cols if c[0]<=a<=c[1]]; assert v,a; return [max(x[i] for x in v) for i in range(3)]
def orbit_d(a,m=1024):   # double precision, only to choose the number of harmonics
    u=np.arange(m)*2*np.pi/m; w=np.cos(u); p=[np.ones(m),w]; S=p[0]/2+2*a*p[1]/6; pw=2*a; f=6.
    for k in range(2,60): f*=k+2; p.append(w**k+p[k-2]); pw*=2*a; S=S+pw*p[k]/f
    G=np.sqrt(8*a/np.sinh(2*a)*S); y=.5*np.log(np.sinh(2*a)/(2*a))-a*w; g1=np.exp(y)/G; return np.max(np.abs(a*np.sin(u)*g1.mean()/g1))
nodes=[]; wsum=arb(0)
for k in range(na):
    x,w=arb.legendre_p_root(na,k,True); a=AMAX/2*(1+x); ad=float(a); Jm,yu,thm=strip(ad); Lm=int(min(A*orbit_d(ad)*1.02+90,1100)); need=max(Lm*Jm+64*yu+2*thm+46/.13,1000); nodes.append((int(256*np.ceil(need/256)),ad,a,w*AMAX/2,Lm,Jm,yu,thm)); wsum+=w
assert abs(wsum-2)<1e-20; nodes.sort(key=lambda t:(t[0],t[1])); KC=470; NT=64
M=np.zeros((n,4,n)); mass=arb(0); tail=0.; base=[0.,0.]; errQ=[0.,0.]; skip=0.; Ntot=0; aliasmax=-1e9; done=0; W2pi=arb(1)/(2*pi*ih)
def group(nu_,lst):
    global mass,tail,skip,Ntot,aliasmax,done
    hs=nu_//2; mm=len(lst); cs=[arb.cos_pi_fmpq(fmpq(2*i,nu_)) for i in range(nu_)]; sn=[arb.sin_pi_fmpq(fmpq(2*i,nu_)) for i in range(nu_)]
    fac=[arb(1)]
    for k in range(1,NT+3): fac.append(fac[-1]*k)
    rows=[]
    for i in range(hs+1):
        w=cs[i]; p=[arb(1),w]; pw=w
        for k in range(2,NT): pw=pw*w; p.append(pw+p[k-2])
        rows.append([p[k]/fac[k+2] for k in range(NT)])
    S=arb_mat(rows)*arb_mat([[(2*t[2])**k for t in lst] for k in range(NT)]); del rows
    ys=[];g1=[];g2=[];par=[]
    for j,t in enumerate(lst):
        a=t[2]; s2=(2*a).sinh(); r=s2/(2*a); c=r.log()/2; pre=8*a/s2; y=[c-a*cs[i] for i in range(hs+1)]; G=[(pre*(S[i,j]+arb(0,'1e-40'))).sqrt() for i in range(hs+1)]
        e=[v.exp() for v in y]; g1.append([e[i]/G[i] for i in range(hs+1)]); g2.append([1/(e[i]*G[i]) for i in range(hs+1)]); ys.append(y)
        U2=r.log()+2*a/(2*a).tanh()-1; dU=4/(2*a).tanh()-1/a-4*a/s2**2; par.append((U2,dU))
    del S
    COS=arb_mat([[cs[(k*i)%nu_]*(1 if 0<i<hs else fmpq(1,2)) for i in range(hs+1)] for k in range(KC+1)]); g1m=arb_mat([[g1[j][i] for j in range(mm)] for i in range(hs+1)]); g2m=arb_mat([[g2[j][i] for j in range(mm)] for i in range(hs+1)])
    c1=COS*g1m; c2=COS*g2m; del COS,g1m,g2m       # Fourier coefficients times hs
    SIN=arb_mat([[sn[(k*i)%nu_]*fmpq(2,k) for k in range(1,KC+1)] for i in range(hs+1)])
    X1=SIN*arb_mat([[c1[k,j]/c1[0,j] for j in range(mm)] for k in range(1,KC+1)]); X2=SIN*arb_mat([[(c2[k,j]-c2[0,j]/c1[0,j]*c1[k,j])/c1[0,j]*c1[0,j]/hs for j in range(mm)] for k in range(1,KC+1)]); del SIN
    for j,t in enumerate(lst):
        _,ad,a,wa,Lm,Jm,yu,thm=t; U2,dU=par[j]
        er=8*max(Jm,thm)*(np.exp(-.13*(KC+1))+np.exp(-.13*(nu_-KC)))/(1-np.exp(-.13)); assert er<1e-20; ee=arb(0,er)
        c0=c1[0,j]/hs; kap=1/c0; Om=c2[0,j]/hs/c0; chi=[2*pi*i/nu_+X1[i,j]+ee for i in range(hs+1)]; dl=[X2[i,j]+ee for i in range(hs+1)]
        ali=.13*(Lm*Jm+64*yu+2*thm-nu_)+np.log(4*Jm*3.); aliasmax=max(aliasmax,ali); al_=np.exp(ali)*1.01
        mu=C0pi*WSCALE*wa*dU/2*(-g*U2/2).exp()/c0**-1; w_=[ (1 if 0<i<hs else fmpq(1,2))*g1[j][i]/c1[0,j] for i in range(hs+1)]
        m1=sum([w_[i]*(-ys[j][i]).exp() for i in range(hs+1)],arb(0))+arb(0,al_); mass+=mu*m1; mud=float(mu)*(1+1e-14); m1d=float(m1)*(1+1e-14)
        E0=np.array(dbl([w_[i]*(-ys[j][i]/2).exp() for i in range(hs+1)])); mh=E0.sum()*(1+1e-9)
        yh=[v/ih for v in ys[j]]; tr=table(yh,range(32)); ts=table(yh,[32*s for s in range(J//32+1)]); Er=np.empty((hs+1,J+1)); Ei=np.empty((hs+1,J+1))
        for k in range(J+1): v=tr[k%32]*ts[k//32]; Er[:,k]=v.real*E0; Ei[:,k]=v.imag*E0
        s0=-(Lm//64)-1; s1=Lm//64; cr=table(chi,[-r for r in range(64)]); cs_=table(chi,[-64*s for s in range(s0,s1+1)],[2*d for d in dl]); ls=np.arange(-Lm,Lm+1); C=np.empty((2*Lm+1,hs+1))
        for i,l in enumerate(ls): r=l%64; s=(l-r)//64-s0; C[i]=cr[r].real*cs_[s].real-cr[r].imag*cs_[s].imag
        Qh=(C@Er)+1j*(C@Ei); del C,Er,Ei,tr,ts,cr,cs_
        eq=2*u_*(hs+40)*mh+al_                       # |computed Q - Q| for every l, alpha
        p2=np.abs(Qh)**2*Kh; cum=p2.cumsum(0); best=(0,2*Lm)
        for k in range(0,Lm-2,4):
            if mud*18*np.max(m1d*Kh-cum[2*Lm-k]+(cum[k-1] if k>0 else 0))>TOL: break
            best=(k,2*Lm-k)
        k1,k2=best; Nl=k2-k1+1; pt=np.sqrt(m1d)+np.sqrt(Nl)*eq; tail+=mud*(max(np.max(m1d*Kh-p2[k1:k2+1].sum(0)),0)+K0*(2*pt*np.sqrt(Nl)*eq+Nl*eq*eq+6*(Nl+10)*u_*pt*pt)); del p2,cum
        wj=mu*W2pi; wd=float(wj); Phi=np.zeros((2,4*J+1)); lst_l=ls[k1:k2+1]
        # coefficients of the residue formula, in balls
        for l0 in range(0,Nl,256):
            L=[int(v) for v in lst_l[l0:l0+256]]; nl=len(L); nus=[l*kap+2*Om for l in L]; lam=[(abs(v)/aom).log()/ih for v in nus]; pos=np.array([bool(v>0) for v in nus]); assert all((v>0) or (v<0) for v in nus)
            q0=[];q1=[];q2=[];Aa=[];Bb=[];A1=[];B1=[];F0=[];G0=[]
            for v,lm,ps in zip(nus,lam,pos):
                z0=v/om; H=1/(1+1/z0**4); N=H*(7*v-20+8*H); dN=-4*H*(1-H)/om*(7*v-20+16*H); Lg=acb(lm*ih,phip if ps else phim); q0.append(-N/v); q1.append(-dN/v); q2.append(N/(v*om)); f0=N*Lg/v; h0=dN*Lg/v-N/(v*om)
                for p,ph in zip(pk,phik):
                    gg=1/(v-om*p); c=(7*v-12)*gg+2*om*p*gg*gg; c_=(7*v-10)*p*gg*gg+4*om*(p*gg)**2*gg; Aa.append(c/4); Bb.append(gg/2); A1.append(c_/4); B1.append(p*gg*gg/2); f0-=(I*ph*c+2*gg)/4; h0-=(I*ph*c_+2*p*gg*gg)/4
                F0.append(f0); G0.append(h0)
            q0,q1,q2,F0,G0=[cpl(v) for v in (q0,q1,q2,F0,G0)]; Aa,Bb,A1,B1=[cpl(v).reshape(nl,4) for v in (Aa,Bb,A1,B1)]
            tr=table(lam,range(64)); ns=2*J//64+1; ts=table(lam,[64*s for s in range(-ns,ns+1)]); phs=ts[(kk//64)+ns].T*tr[kk%64].T; dz=np.where(pos[:,None],dp,dm); X=1j*dz*phs
            F=X*q0[:,None]+np.concatenate([Aa,Bb],1)@BAS; F1=X*(q1[:,None]+1j*eta*q2[:,None])+np.concatenate([A1,B1],1)@BAS; F[:,z]=F0; F1[:,z]=G0
            dmx=np.maximum(np.abs(dp),np.abs(dm)); mx=lambda v:np.abs(v).max(0)
            ph0=dmx*mx(q0)+(mx(Aa)[:,None]*np.abs(dk)+mx(Bb)[:,None]*np.abs(dk)*aeta).sum(0); ph1=dmx*(mx(q1)+aeta*mx(q2))+(mx(A1)[:,None]*np.abs(dk)+mx(B1)[:,None]*np.abs(dk)*aeta).sum(0); ph0[z]=np.abs(F0).max(); ph1[z]=np.abs(G0).max()
            Phi[0]=np.maximum(Phi[0],ph0); Phi[1]=np.maximum(Phi[1],ph1)
            q_=Qh[k1+l0:k1+l0+nl]; Q=np.concatenate([q_[:,:0:-1].conj(),q_],1); ar=[np.ascontiguousarray(v) for v in (Q.real,Q.imag,F.real,F.imag,F1.real,F1.imag)]
            lib.acc(nl,n,nth,*[ptr(v) for v in ar],ptr(M),ctypes.c_double(wd),ctypes.c_double(1e-36))
        for i in range(2):
            s=wd*K0*Phi[i].sum()*(1+1e-9); base[i]+=s*pt*pt; errQ[i]+=s*(2*np.sqrt(Nl)*eq*pt+Nl*eq*eq)
        skip+=1.01e-18*K0*Phi.max(0).sum()*np.sqrt(Nl)*pt; Ntot+=Nl; done+=1
        if done%25==0: print('node %d/%d n_u %d a %.3f harmonics %d time %.0fs radius %.1e'%(done,na,nu_,ad,Ntot,time.time()-t0,RMAX[0]),flush=True)
i=0
while i<len(nodes):
    j=i
    while j<len(nodes) and nodes[j][0]==nodes[i][0] and j-i<40: j+=1
    group(nodes[i][0],nodes[i:j]); i=j
assert RMAX[0]<1e-18 and aliasmax<-40
Mc=M[:,0]+1j*M[:,1]; Gc=M[:,2]+1j*M[:,3]; b,a_=np.indices((n,n)); low=(a_+b)>n-1
for X in (Mc,Gc): X[low]=X[::-1,::-1].T[low]
Mc=Mc*sK[:,None]*sK; Gc=Gc*sK[:,None]*sK
c=100*u_+2*(Ntot+40)*u_*1.5; err=[(base[i]*c+errQ[i]+skip)*(1+1e-6)+1e-12 for i in range(2)]
np.savez(out+'.npz',M=Mc,M1=Gc)
meta=dict(A=A,invh=ih,na=na,theta=ths,om=[OMRE,OMIM],err=err[0],err1=err[1],tail_over_S=tail*(1+1e-9),harmonics=Ntot,mass_minus_1=float(mass-1),alias=aliasmax,radius=RMAX[0],wscale=str(os.environ.get('WSCALE','1')))
json.dump(meta,open(out+'.json','w'),indent=1)
print('RESULT matrix A=%d h=1/%d na=%d theta=%s error<=%.3e derivative<=%.3e tail/S<=%.3e mass-1=%.4e alias e^%.0f harmonics=%d time=%.0fs rss=%d OK'%(A,ih,na,ths,err[0],err[1],tail,float(mass-1),aliasmax,Ntot,time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
