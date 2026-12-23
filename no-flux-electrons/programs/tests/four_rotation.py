# Fourth set: Lemma E and the limit Dl -> 1. (a) exact lowest state on 4x4, rotation of a sub-square, all identities; (b) isotropic magnet Dl=1, spin waves on top of charge order, uniform flux, d=3.
# Run with argument a or b (two runs; the first version did both in one process and reached 698 MB).
import sys, numpy as np, math, resource, scipy.sparse as sp, scipy.sparse.linalg as sl
def mem(where):
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>500: print("STOP own memory limit",where,m); sys.exit(1)
    return m
rng=np.random.default_rng(5); PART=sys.argv[1]
L=4; V=16; dim=1<<V; st=np.arange(dim); bits=((st[:,None]>>np.arange(V))&1).astype(np.int8)
bonds=[(x+L*y,((x+1)%L)+L*y) for x in range(L) for y in range(L)]+[(x+L*y,x+L*((y+1)%L)) for x in range(L) for y in range(L)]
sub=np.array([(x+y)%2 for y in range(L) for x in range(L)])*2-1
def ham(Dl,A,sec=None):   # -sum(e^{iA}S+_xS-_y+hc)+2Dl S3S3
    I=st if sec is None else st[bits.sum(1)==sec]; pos=-np.ones(dim,int); pos[I]=np.arange(len(I)); n=len(I)
    d=np.zeros(n); R=[];C=[];X=[]
    for (x,y),a in zip(bonds,A):
        d+=2*Dl*(bits[I,x]-.5)*(bits[I,y]-.5)
        m=(bits[I,y]==1)&(bits[I,x]==0); s=I[m]; t=s^(1<<x)^(1<<y)
        R+=[pos[t].astype(np.int32)]; C+=[pos[s].astype(np.int32)]; X+=[np.full(len(s),-np.exp(1j*a))]
    R,C,X=map(np.concatenate,(R,C,X)); M=sp.csr_matrix((X,(R,C)),shape=(n,n)); del R,C,X
    return sp.linalg.aslinearoperator(M)+sp.linalg.aslinearoperator(M.getH().tocsr())+sp.linalg.aslinearoperator(sp.diags(d).tocsr()),I
def low(Dl,A,sec=8):
    H,I=ham(Dl,A,sec); w,v=sl.eigsh(H,k=1,which='SA',ncv=40); psi=np.zeros(dim,complex); psi[I]=v[:,0]; return w[0],psi
def rot(psi,Y):   # exp(-i th S2), th=sub*pi/2 at the sites of Y
    p=psi.reshape((2,)*V)   # axis k <-> bit V-1-k
    for x in Y:
        th=sub[x]*math.pi/2; c,s=math.cos(th/2),math.sin(th/2); u=np.array([[c,s],[-s,c]])  # basis (down=0,up=1)
        p=np.moveaxis(np.tensordot(u,p,axes=(1,V-1-x)),0,V-1-x)
    return p.reshape(-1)
def corr(psi):
    out=[]
    for x,y in bonds:
        z=(bits[:,x]-.5)*(bits[:,y]-.5); r=-(abs(psi)**2*z).sum()
        m=(bits[:,y]==1)&(bits[:,x]==0); s=st[m]; hop=(psi[s^(1<<x)^(1<<y)].conj()*psi[s]).sum()   # <S+_x S-_y>
        out.append((r,hop))
    return out
if PART=='a':
    sq=lambda k:[x+L*y for x in range(k) for y in range(k)]
    print("(a) direct energy of the rotated state minus E, against 2(1-Dl) sum_{b in Y}(p-r) + surface terms")
    for Dl in (.3,.977,1.3):
        for amp in (0,.3):
            A=amp*rng.normal(size=32); E,psi=low(Dl,A); H,_=ham(Dl,A); C=corr(psi)
            mem('ED')
            for name,Y in (("2x2",sq(2)),("3x3",sq(3)),("all",list(range(16)))):
                phi=rot(psi,Y); dE=(phi.conj()@(H@phi)).real-E
                inn=[(b,c) for b,c in zip(range(32),C) if bonds[b][0] in Y and bonds[b][1] in Y]
                S=sum(2*(1-Dl)*(c[1].real/2-c[0]) for b,c in inn)
                nsurf=sum((x in Y)!=(y in Y) for x,y in bonds)
                # surface bond: loses at most its own energy, |.|<=2*(1/2+Dl/4) each side; phases cost <= const*|A_b|
                ph=sum(abs(A[b]) for b,_ in inn)
                zs=sum(4*Dl*c[0]-Dl*2*(np.exp(1j*A[b])*c[1]).real for b,c in inn)
                if amp==0 and name=="all": print("   Dl=%.3f A=0 all: dE-formula %.1e"%(Dl,dE-S))
                print("   Dl=%.3f amp=%.1f %s: dE=%+.4f >=0:%s ; |dE-bulk|/(surface bonds+sum|A|)=%.3f ; sum_Y(z-Dl s)/|Y|=%+.4f"%(Dl,amp,name,dE,dE>-1e-9,abs(dE-S)/max(nsurf+ph,1e-9) if nsurf+ph>0 else 0,zs/len(Y)))
    print("   twist pi in direction 1, 4x4: (E-E0)/(l_1 V):",end=" ")
    tw=np.array([math.pi/4]*16+[0]*16); l1=2-2*math.cos(math.pi/4)
    for Dl in (0,.5,.9,.977,1,1.3,2,4): print("Dl=%g: %.4f"%(Dl,(low(Dl,tw)[0]-low(Dl,0*tw)[0])/(l1*16)),end="; ")
    print()
else:
    print("(b) Dl=1, charge-ordered state, spin waves: e(B)-e(0)=(1/2)mean[sqrt(36-h_B^2)-sqrt(36-h_0^2)] per site, B=2pi/q")
    def harper(q,nk):
        ev=[]
        for kx in (np.arange(nk)+.5)*2*math.pi/(q*nk):
            for ky in (np.arange(nk)+.5)*2*math.pi/(q*nk):
                M=np.diag(2*np.cos(ky+2*math.pi*np.arange(q)/q)).astype(complex)
                for j in range(q): M[j,(j+1)%q]+=np.exp(1j*kx); M[(j+1)%q,j]+=np.exp(-1j*kx)
                ev.append(np.linalg.eigvalsh(M))
        return np.concatenate(ev)
    def e3(h2):   # integrate over k3 with a fine mesh after exact shift
        k=(np.arange(2000)+.5)*math.pi/2000; c=2*np.cos(k); s=0
        for z in np.array_split(h2,len(h2)//200+1): s+=np.sqrt(36-(z[:,None]+c[None,:])**2).sum()
        return s/len(h2)/2000
    def e0(n):
        p=(np.arange(n)+.5)*math.pi/n; cc=2*np.cos(p); return e3((cc[:,None]+cc[None,:]).ravel())
    a,b=e0(200),e0(400); ref=b+(b-a)/7
    for q in (4,8,16,32,64):
        ev=harper(q,max(2,64//q)); de=.5*(e3(ev)-ref); l=4-ev.max()
        print("   q=%3d B=%.4f: cost per site %.3e, l_1=%.4f, cost/l_1=%.4f, cost/B^2=%.4f"%(q,2*math.pi/q,de,l,de/l,de/(2*math.pi/q)**2))
print("RESULT ok MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
