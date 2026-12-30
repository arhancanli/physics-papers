# Program B for Theorem 2, written separately from pair_point.py. Differences: amplitudes g(r;F) for ORDERED holes at 0 and r in the gauge of the centre, only the second hole hops, the hops of the
# first one follow from the exchange operator Pi, (Pi g)(r;F) = -(-1)^{|r|} g(-r;F-r); own choice of the configurations; adaptive squares in k; the levels nu and e(c0) come from band_b.cpp.
# H_k = D + A_k + Pi A_k Pi on functions with Pi g = g. A_k = hops of hole 2 by e with the factor exp(ik.e/2).
# usage: pair_point_b.py NCONF J tp V [J tp V ...]     BIN = folder of the compiled band_b
import sys,os,math,subprocess,resource,numpy as np,scipy.sparse as sp,scipy.sparse.linalg as sla
UN=((1,0),(-1,0),(0,1),(0,-1));DI=((1,1),(-1,-1),(1,-1),(-1,1));nm=np.linalg.norm;BIN=os.environ.get("BIN",".")
def swap(c): r,F=c;return ((-r[0],-r[1]),frozenset((a-r[0],b-r[1]) for a,b in F)),(1 if (r[0]+r[1])%2 else -1)
def diagonal(c,J,V):
    r,F=c;b=0
    for x,y in F:
        for a,d in UN:
            z=(x+a,y+d)
            if z!=(0,0) and z!=r and z not in F: b+=1
    q=r[0]**2+r[1]**2;return J/2*(8-(q==1)+b)+V/math.sqrt(q)
def moves(c):          # hop of the second hole: (new configuration, kind, step)
    r,F=c
    for kind,ds in ((0,UN),(1,DI)):
        for e in ds:
            z=(r[0]+e[0],r[1]+e[1])
            if z==(0,0): continue
            wrong=z in F;G=F-{z}
            if (kind==1)==wrong: G=G|{r}          # the electron from z arrives at r: other label for unit steps, same label for diagonal ones
            yield (z,frozenset(G)),kind,e
class Space:
    def __init__(s,J,tp,V,want):
        s.J,s.tp,s.V=J,tp,V;s.ix={};s.cf=[];s.D=[]
        for r in ((1,0),(0,1)): s.add((r,frozenset()))
        g=None;cut=.02
        while True:
            s.build();E,v=s.ground(0,0,g);amp=abs(v);n0=len(s.cf)
            if n0>=2*want: break
            while True:
                for i in range(n0):
                    if amp[i]<cut*.5: continue
                    for c,kind,e in moves(s.cf[i]):
                        if c not in s.ix:
                            d=max(diagonal(c,J,V)-E,1.)
                            if amp[i]*(tp if kind else 1.)/d>cut: s.add(c)
                if len(s.cf)>1.4*n0 or cut<1e-7: break
                cut*=.6
            if len(s.cf)==n0: break
            g=np.concatenate([v,np.zeros(len(s.cf)-n0,complex)])
        s.E,s.v=E,v
    def add(s,c):
        for z in (c,swap(c)[0]):
            if z not in s.ix: s.ix[z]=len(s.cf);s.cf.append(z);s.D.append(diagonal(z,s.J,s.V))
    def build(s):
        N=len(s.cf);R=[];C=[];W=[];X=[];Y=[];out={}
        for i,c in enumerate(s.cf):
            for z,kind,e in moves(c):
                j=s.ix.get(z)
                if j is None: j=out.setdefault(z,N+len(out))
                R.append(j);C.append(i);W.append(s.tp if kind else -1.);X.append(e[0]/2);Y.append(e[1]/2)
        # exchange partners of the outer configurations
        allc=dict(s.ix);allc.update(out)
        for z in list(out):
            w=swap(z)[0]
            if w not in allc: allc[w]=len(allc)
        s.N,s.M=N,len(allc);p=np.zeros(s.M,int);q=np.zeros(s.M)
        for c,i in allc.items(): z,sg=swap(c);p[allc[z]]=i;q[allc[z]]=sg
        s.p,s.q=p,q;s.R,s.C,s.W,s.X,s.Y=map(np.array,(R,C,W,X,Y));s.Dv=np.array(s.D)
    def Pi(s,x): return s.q[:len(x)]*x[s.p[:len(x)]]
    def A(s,w): return sp.csr_matrix((w,(s.R,s.C)),shape=(s.M,s.N))
    def op(s,w):                                   # x -> A x + Pi A Pi x, values on all M configurations
        a=s.A(w);return lambda x:(lambda y:y+s.Pi(y))(a@x)          # for x with Pi x = x
    def H(s,kx,ky):
        f=s.op(s.W*np.exp(1j*(kx*s.X+ky*s.Y)));return lambda x:f(x)+np.concatenate([s.Dv*x,np.zeros(s.M-s.N)])
    def ground(s,kx,ky,g=None):
        h=s.H(kx,ky);N=s.N
        def mv(x): x=x.ravel();y=(x+s.Pi(x))/2;return h(y)[:N]+9*s.J*(x-y)        # the part with the wrong exchange sign is moved far up
        if g is None: g=np.array([(1 if abs(c[0][0])==1 else -1)*(not c[1])*(abs(c[0][0])+abs(c[0][1])==1) for c in s.cf],complex)
        g=(g+s.Pi(g))/2;w,v=sla.eigsh(sla.LinearOperator((N,N),matvec=mv,dtype=complex),k=1,which="SA",v0=g,tol=1e-9,ncv=30,maxiter=4000);v=v[:,0];v=(v+s.Pi(v))/2;return w[0],v/nm(v)
def levels(J,tp,V,cs):
    f="%s/point_b_%d"%(BIN,os.getpid());open(f+".par","w").write("%.15g %.15g 1 %.15g %.15g %.15g 0\n"%(J,V,tp,J,J));d,b=os.path.split(f)
    o=subprocess.run([BIN+"/band_b",d,b]+["%.3f"%c for c in cs],capture_output=True,text=True,check=True).stdout;os.remove(f+".par")
    return [(float(z.split()[1])-1e-4)*J/9 for z in o.split(" c=")[1:]]
def run(n,J,tp,V):
    s=Space(J,tp,V,n);N=s.N;pad=lambda x:np.concatenate([x,np.zeros(s.M-N,complex)]);E,P=s.ground(0,0,s.v);h0=s.H(0,0);y=h0(P);E=np.vdot(P,y[:N]).real;r0=nm(y-E*pad(P))
    cs=(0.,.90,.92,.94,.95,.96);lv=levels(J,tp,V,cs);nu=lv[0];g=nu-E;c0=max(c for c,l in zip(cs[1:],lv[1:]) if l>E+1e-3*J/9);El=E-r0**2/g;dl=math.sqrt(2)*r0/g
    # small k: exact ground state Psi, first order response y; all norms bounded through the numerical vectors
    d1=s.op(1j*s.W*s.X);d2=s.op(-s.W*s.X**2);b=d1(P);b2=d2(P);pr=lambda x:x-P*np.vdot(P,x)
    def mv(x): x=x.ravel();z=(x+s.Pi(x))/2;return pr(h0(pr(z))[:N]-E*pr(z))+P*np.vdot(P,z)+x-z
    dg=np.maximum(s.Dv-E,.3);chi,_=sla.cg(sla.LinearOperator((N,N),matvec=mv,dtype=complex),pr(b[:N]),rtol=1e-10,maxiter=5000,M=sla.LinearOperator((N,N),matvec=lambda x:x.ravel()/dg,dtype=complex));chi=pr((chi+s.Pi(chi))/2)
    res=b-h0(chi)+E*pad(chi);a1=4*tp+2;a2=2*tp+1;rr=nm(res)+(E-El)*nm(chi)              # a1, a2 bound the norms of H', H'' (sum of all hops)
    first=.5*np.vdot(P,b2[:N]).real;ef=nm(b2)*dl+.5*a2*dl**2;sec=(np.vdot(chi,b[:N])+np.vdot(chi,res[:N])).real;es=2*(abs(np.vdot(P,b[:N]))+nm(b)*dl)*(nm(chi)*dl+abs(np.vdot(P,chi)))+(E-El)*nm(chi)**2;w=a1*dl/math.sqrt(g)
    up=(math.sqrt(sec+es+rr**2/g)+w)**2;dn=max(0.,math.sqrt(max(sec-es,0.))-w)**2;hm,hp=first-ef-up,first+ef-dn
    n1=8*tp/math.sqrt(2)+4;n2=4*tp+2;n3=(8*tp/math.sqrt(8)+1);yb=nm(chi)+(rr+n1*dl)/g
    def small(k):
        # trial Psi - k y: residual <= q2 k^2 + q3 k^3, energy >= E0 + h k^2 - c k^3
        q2=n2/2+n1*yb;q3=(n2/2+hp)*yb+n3/6*(1+k*yb);return hm-(q3+yb*(q2+k*q3))*k-(q2*k+q3*k*k)**2/(g-hp*k*k)
    ks=next((k for k in (.1,.09,.08,.07,.06,.05,.04,.03,.02) if small(k)>.01),0.);low=small(ks) if ks else -1.
    # adaptive squares in 0 <= k2 <= k1
    K=max(2*math.acos(c0),2*math.acos(math.sqrt(c0)))*1.0001;todo=[(0.,0.,K)];count=0;worst=low;ok=ks>0 and hm>0;vec=P
    while todo and ok:
        x,y0,a=todo.pop()
        if y0>=x+a or math.hypot(x+a,y0+a)<=ks or math.cos(x/2)*math.cos(y0/2)<=c0: continue
        far=math.hypot(x+a,y0+a);d=a/math.sqrt(2);kx,ky=x+a/2,y0+a/2
        if d>.45*math.hypot(kx,ky):
            todo+=[(x+i*a/2,y0+j*a/2,a/2) for i in (0,1) for j in (0,1)];continue
        e,z=s.ground(kx,ky,vec);vec=z;t=s.H(kx,ky)(z);e=np.vdot(z,t[:N]).real;rho=nm(t-e*pad(z));ph=1j*s.W*np.exp(1j*(kx*s.X+ky*s.Y));u=[s.op(ph*q)(z) for q in (s.X,s.Y)];gr=[np.vdot(z,q[:N]).real for q in u];count+=1
        u=[q-l*pad(z) for q,l in zip(u,gr)];gn=math.sqrt(nm(u[0])**2+nm(u[1])**2);az=abs(z);m=s.A(abs(s.W)*(s.X**2+s.Y**2))@az;m=m+m[s.p];q2=float(az@m[:N]);de=nm(gr)*d+q2*d*d/2;rs=rho+gn*d+nm(m)*d*d/2
        lo=e-de-rs**2/(nu-e-de) if nu>e+de else -1e9
        if lo>E+.02*far**2: worst=min(worst,(lo-E)/far**2)
        elif a<.01: ok=False
        else: todo+=[(x+i*a/2,y0+j*a/2,a/2) for i in (0,1) for j in (0,1)]
    print("B: J=%g tp=%g V=%g ordered configurations %d+%d | E2 in [%.6f, %.6f] residual %.1e nu-E2 %.4f | h in [%.4f, %.4f] | k_s %.2f c0 %.2f squares %d, (E(k)-E2)/k^2 >= %.4f | %s MB %d"%(J,tp,V,N,s.M-N,El,E,r0,g,hm,hp,ks,c0,count,worst,"K0 IS THE ONLY MINIMUM" if ok else "NOT SHOWN",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//10**6),flush=True)
if __name__=="__main__":
    a=list(map(float,sys.argv[2:]))
    for i in range(0,len(a),3): run(int(sys.argv[1]),*a[i:i+3])
