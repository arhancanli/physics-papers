# One parameter point (t = 1): (1) bounds h_- <= h <= h_+ in E2(K0+k) = E2(K0) + h|k|^2 + O(k^4); (2) E2(K0+k) > E2(K0) for every k != 0 (momentum K0 is the only minimum of the band).
# (2) has three parts: |cos(kx/2)cos(ky/2)| <= c0: comparison bound e(c0) of band_a.py; |k| <= k_s <= .1: second order perturbation theory with explicit remainder;
# the rest: Temple's inequality on patches of a polar grid in 0 <= angle <= pi/4 (the band has the symmetry of the square). nu = e(0) bounds the second level at every momentum.
# All vectors have finite support, all residuals include every configuration that is reached by one hop. Double precision.
# usage: pair_point.py NCONF J tp V [J tp V ...]
import sys,math,resource,numpy as np,scipy.sparse as sp,scipy.sparse.linalg as sla
from trial_make import make,D4,DG,diag
from band_a import bound
n=np.linalg.norm
class Pt:
    def __init__(s,nc,J,tp,V):
        st,idx,v,_=make(J,V,tp,nc,"pt");s.N=N=len(st);R=[];C=[];W=[];X=[];Y=[];out={};s.D=np.array([J/2*(8-a+b)+V/math.sqrt(r2) for a,b,r2 in (diag(h,F) for h,F in st)])
        for i,(h,F) in enumerate(st):
            for k in (0,1):
                x=h[k]
                for ds,kind in ((D4,0),(DG,1)):
                    for e in ds:
                        y=(x[0]+e[0],x[1]+e[1])
                        if y in h: continue
                        G=set(F);d=y in G;G.discard(y)
                        if d==(kind==1): G.add(x)
                        m=[h[0],h[1]];m[k]=y;sg=1
                        if m[1]<m[0]: m.reverse();sg=-1
                        o=m[0]
                        if (o[0]+o[1])&1: sg=-sg
                        c=(((0,0),(m[1][0]-o[0],m[1][1]-o[1])),frozenset((a-o[0],b-o[1]) for a,b in G));j=idx.get(c)
                        if j is None: j=out.setdefault(c,N+len(out))
                        R.append(j);C.append(i);W.append(sg*(tp if kind else -1.));X.append(e[0]/2);Y.append(e[1]/2)
        s.M=N+len(out);s.R,s.C=np.array(R),np.array(C);s.W,s.X,s.Y=map(np.array,(W,X,Y));s.P=v/n(v);s.J,s.tp,s.V=J,tp,V;s.L2=s.X**2+s.Y**2
    def mat(s,w): return sp.csr_matrix((w,(s.R,s.C)),shape=(s.M,s.N))
    def ham(s,kx,ky): return s.mat(s.W*np.exp(1j*(kx*s.X+ky*s.Y)))+sp.csr_matrix((s.D,(range(s.N),)*2),shape=(s.M,s.N))
def run(nc,J,tp,V):
    q=Pt(nc,J,tp,V);N=q.N;pad=lambda x:np.concatenate([x,np.zeros(q.M-N,x.dtype)]);u=J/9
    p=dict(J=J,V=V,t=1.,tp=tp,us=J,R=5);nu=bound(p,0.,0.,0.)[0]
    # ---- level at K0, mass
    H=q.ham(0,0).real.tocsr();P=q.P;E=float(P@(H@P)[:N]);r0=n(H@P-E*pad(P));g=nu-E;E0=E-r0**2/g;dl=math.sqrt(2)*r0/g
    H1=q.mat(1j*q.W*q.X);H2=q.mat(-q.W*q.X**2);b=H1@P;A0=(H[:N]-E*sp.identity(N)).tocsr();Q=lambda x:x-P*(P@x)
    y,_=sla.cg(sla.LinearOperator((N,N),matvec=lambda x:Q(A0@Q(x))+P*(P@x)),Q(b[:N].imag),rtol=1e-10,maxiter=6000,M=sp.diags(1/np.maximum(A0.diagonal(),.3)));chi=1j*Q(y)
    r=b-(H@chi-E*pad(chi));rr=n(r)+(E-E0)*n(chi);n1=4*tp+2;n2=2*tp+1.   # norms of H', H'' in one direction: sums of all hops (8 t' with |x-part| 1/2, 4 t with 1/2)
    c1=.5*float((P@(H2@P)[:N]).real);d1=.5*(2*n(H2@P)*dl+n2*dl*dl);Sq=float((np.vdot(chi,b[:N])+np.vdot(chi,r[:N])).real)
    par=2*(abs(np.vdot(P,b[:N]))+n(b)*dl)*(abs(np.vdot(P,chi))+n(chi)*dl)+(E-E0)*n(chi)**2;sm=n1*dl/math.sqrt(g)
    slo=max(0,math.sqrt(max(Sq-par,0))-sm)**2;shi=(math.sqrt(Sq+par+rr**2/g)+sm)**2;hm,hp=c1-d1-shi,c1+d1-slo
    # ---- small k: trial vector Psi - k y with the exact Psi; |y| <= Y; E(k) >= E0 + h k^2 - c3 k^3 - (q2 k^2 + q3 k^3)^2/(nu - E - hp k^2)
    N1=8*tp/math.sqrt(2)+4;N2=4*tp+2;N3=8*tp*2**-1.5+1;Yn=n(chi)+(rr+N1*dl)/g       # sums over all hops of |W||Delta|, |W||Delta|^2, |W||Delta|^3
    q2=.5*N2+N1*Yn;q3=.5*N2*Yn+hp*Yn+N3/6*(1+.1*Yn);c3=q3+Yn*(q2+.1*q3)
    f=lambda k:(hm*k*k-c3*k**3-(q2*k*k+q3*k**3)**2/(nu-E-hp*k*k))/(k*k)     # decreasing in k
    ks=next((k for k in (.1,.08,.065,.05,.04,.03,.02,.01) if f(k)>.02),None);small=f(ks) if ks else -1
    # ---- comparison region
    c0=None
    for c in (.96,.95,.94,.92,.9,.87,.84,.8,.75,.7):
        e=bound(p,0.,0.,c)[0]
        if e>E+2e-3*u: c0=c;break
    kmax=2*math.sqrt(2)*math.acos(math.sqrt(c0))           # largest |k| with cos(kx/2)cos(ky/2) >= c0: on the diagonal cos^2(k/(2 sqrt2)) = c0
    kmax=max(kmax,2*math.acos(c0))
    # ---- Temple on patches
    rad=[ks or .1]
    while rad[-1]<kmax: rad.append(rad[-1]*1.2)
    worst=1e9;cnt=0;v0=P.astype(complex);L=q.L2;Wa=abs(q.W)
    for a in range(len(rad)-1):
        na=4
        for j in range(na):
            R0=(rad[a]+rad[a+1])/2;ph=(j+.5)*math.pi/4/na;d=math.hypot((rad[a+1]-rad[a])/2,rad[a+1]*math.pi/8/na);kx,ky=R0*math.cos(ph),R0*math.sin(ph)
            Hk=q.ham(kx,ky);w,vv=sla.eigsh(Hk[:N],k=1,which="SA",v0=v0,tol=1e-7);z=vv[:,0]/n(vv[:,0]);y0=Hk@z;e=float(np.vdot(z,y0[:N]).real);rho=n(y0-e*pad(z));v0=z
            pf=1j*q.W*np.exp(1j*(kx*q.X+ky*q.Y));vx=q.mat(pf*q.X)@z;vy=q.mat(pf*q.Y)@z;gx=float(np.vdot(z,vx[:N]).real);gy=float(np.vdot(z,vy[:N]).real);vx=vx-gx*pad(z);vy=vy-gy*pad(z)
            G=np.array([[np.vdot(vx,vx).real,np.vdot(vx,vy).real],[np.vdot(vx,vy).real,np.vdot(vy,vy).real]]);g1=math.sqrt(np.linalg.eigvalsh(G)[1])
            az=abs(z);s2=q.mat(Wa*L)@az;m2=float(az@s2[:N]);dE=math.hypot(gx,gy)*d+.5*m2*d*d;res=rho+d*g1+.5*d*d*n(s2)
            lo=e-dE-res**2/(nu-e-dE) if nu>e+dE else -1e9;worst=min(worst,(lo-E)/rad[a+1]**2);cnt+=1   # divided by the largest |k|^2 of the patch
    ok=small>0 and worst>0 and hm>0
    print("J=%g tp=%g V=%g states %d+%d | E2 in [%.6f, %.6f] residual %.1e nu-E2 %.4f | h in [%.4f, %.4f] mass <= %.3f | |k| <= %.3f: (E(k)-E2)/k^2 >= %.4f | c0 %.2f |k| <= %.3f: %d patches, (E(k)-E2)/k^2 >= %.4f | %s MB %d"%(J,tp,V,N,q.M-N,E0,E,r0,g,hm,hp,1/(2*hm),ks or 0,small,c0,kmax,cnt,worst,"K0 IS THE ONLY MINIMUM" if ok else "NOT SHOWN",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//10**6),flush=True)
if __name__=="__main__":
    a=list(map(float,sys.argv[2:]))
    for i in range(0,len(a),3): run(int(sys.argv[1]),*a[i:i+3])
