"""Free unpaired electrons (floating point; no part of a proof): an attack on the lemma on walls, the band, the parity of the lowest state, and models that must NOT pass.
h = iA: 6 corners per cell, matrix entries 2i chi on the triangles 1->2->3->1, 4->5->6->4, 2ix from 3 to 6, 2ix s_l from corner k of v to corner k+3 of v+e_k, only between equal senses.
Attack: choose the region Omega, the senses after the reversal, the missing bonds and the signs s_l by simulated annealing such that the gain per bond of Gamma is as small as possible."""
import numpy as np, sys, time, resource
ok=True; rng=np.random.default_rng(7)
def need(name,cond,val=''):
    global ok; ok&=bool(cond); print(('ok    ' if cond else 'WRONG ')+name,val,flush=True)
def bonds(Lx,Ly): return [(a+Lx*b,(a+1)%Lx+Lx*b,0) for b in range(Ly) for a in range(Lx)]+[(a+Lx*b,a+Lx*((b+1)%Ly),1) for b in range(Ly) for a in range(Lx)]
def amat(V,B,s,chi,x,live,tri=1.):
    A=np.zeros((6*V,6*V)); i=6*np.arange(V)
    for a,b,y in ((0,1,1),(1,2,tri),(2,0,tri),(3,4,1),(4,5,tri),(5,3,tri)): A[i+a,i+b]+=2*chi*y
    A[i+2,i+5]+=2*x
    for (v,w,k),q,l in zip(B,s,live):
        if l: A[6*v+k,6*w+k+3]+=2*x*q
    return A-A.T
def lnZ(A,b):
    e=np.abs(np.linalg.eigvalsh(1j*A)); return .25*b*e.sum()+.5*np.log1p(np.exp(-b*e)).sum()     # every pair +-e once, without the constant
def kap(x,b): return 4/np.sqrt(3+x*x)-.56/b
def cstar(x,b): B=2*(4+x); e0=kap(x,b)/(2*x+4); return .5*(np.sqrt(B*B+x*x*e0*e0)-B)
# the pattern after the reversal is tau; Gamma = live bonds across Omega with equal tau; bonds across Omega with unequal tau are taken out
def setup(c,V,B):
    s,tau,Om,dead=c; cut=np.array([Om[v]!=Om[w] for v,w,_ in B]); eq=np.array([tau[v]==tau[w] for v,w,_ in B]); G=cut&eq&~dead; return s,tau,eq&~dead,G
def gain(c,V,B,x,b,tri=1.):
    s,tau,lv,G=setup(c,V,B)
    return np.inf if not G.any() else (lnZ(amat(V,B,s,tau,x,lv,tri),b)-lnZ(amat(V,B,s,tau,x,lv&~G,tri),b))/(b*G.sum())
def steps(c,V,B,x,b):                       # steps 1 to 3 of the proof, with the rotation W written out
    s,tau,lv,G=setup(c,V,B); A0=amat(V,B,s,tau,x,lv&~G); A1=amat(V,B,s,tau,x,lv); e,U=np.linalg.eigh(1j*A0); t=(U*(1+np.tanh(-b*e/2)))@U.conj().T; t=t.conj() if abs((1j*A0*t).sum().real-(-(e*np.tanh(b*e/2)).sum()))>1e-6 else t
    # t_jk = <a_j a_k>; energy = (1/4) sum h_jk t_jk
    E=lambda A,t: .25*(1j*A*t).sum().real
    cutc={}; other={}
    for (v,w,k),g in zip(B,G):
        if g: cutc.setdefault(v,[]).append(k); other[v,k]=6*w+k+3
    k1=1e9; e1=1e9; O=np.eye(6*V); eb=kap(x,b)/(2*x+4); th=np.arctan2(x*eb,2*(4+x)); rot=[]
    for v,ks in cutc.items():
        for k in ks: k1=min(k1,sum(2*abs(t[6*v+k,6*v+j]) for j in range(3) if j!=k))
        unc=[j for j in (0,1,2,5) if j not in ks and j!=0 or (j==0 and 0 not in ks)]; val,l,cc=max((abs(t[6*v+l,6*v+j]),l,j) for l in ks for j in unc); e1=min(e1,val)
        ap=other[v,l]; cn=6*v+cc; h=1j*A1[6*v+l,ap]*t[6*v+l,cn]; sg=-np.sign(h.real); rot.append((ap,cn,sg))
    for ap,cn,sg in rot:
        Q=np.eye(6*V); Q[ap,ap]=Q[cn,cn]=np.cos(th); Q[ap,cn]=sg*np.sin(th); Q[cn,ap]=-sg*np.sin(th); O=Q@O
    t2=O@t@O.T; low=(E(A0,t)-E(A1,t2))/G.sum(); return k1/kap(x,b),e1/eb,low/cstar(x,b)
def anneal(Lx,Ly,x,b,n,start):
    B=bonds(Lx,Ly); V=Lx*Ly; nb=len(B); par=np.arange(V)%Lx+np.arange(V)//Lx
    Om={'one':np.arange(V)==0,'half':np.arange(V)%Lx<Lx//2,'check':par%2==0,'random':rng.random(V)<.5}[start]
    c=[rng.choice([-1,1],nb) if start!='half' else np.ones(nb,int),np.ones(V,int) if start!='random' else rng.choice([-1,1],V),Om.copy(),np.zeros(nb,bool)]; g=gain(c,V,B,x,b); best=(g,c)
    for i in range(n):
        T=.03*x*(1-i/n)**2+1e-5; d=[a.copy() for a in c]; r=rng.random()
        if r<.45: d[0][rng.integers(nb)]*=-1
        elif r<.65: q=rng.integers(nb); d[3][q]=~d[3][q]
        elif r<.85: q=rng.integers(V); d[2][q]=~d[2][q]
        else: d[1][rng.integers(V)]*=-1
        gg=gain(d,V,B,x,b)
        if gg<g or (np.isfinite(gg) and rng.random()<np.exp((g-gg)/T)): c,g=d,gg
        if g<best[0]: best=(g,c)
    return best,V,B
if __name__=='__main__':
    print('c_* for b = infinity at x = 1/2, 1, 3/2:',*(f'{cstar(x,1e9):.5f}' for x in (.5,1,1.5)),'  at x = 1, b = 1/0.00106:',f'{cstar(1,1/.00106):.5f}, times b: {cstar(1,1/.00106)/.00106:.3f}')
    t0=time.time(); allr=[]; best1=9.
    for x in (.3,1.,1.5):
        for b in (1.,4.,1/.00106):
            r=[]
            for start,(Lx,Ly) in (('one',(4,3)),('half',(4,4)),('check',(4,4)),('random',(4,3))):
                (g,c),V,B=anneal(Lx,Ly,x,b,1600,start); q=steps(c,V,B,x,b); r.append((g,start,*q))
            m=min(r); allr+=r; best1=min(best1,m[0]) if x==1. else best1; lo=[min(a[i] for a in r) for i in (2,3,4)]
            need(f'x={x} b={b:6.1f}: smallest gain per bond after optimisation {m[0]:.4f} ({m[1]}) >= c_* = {cstar(x,b):.5f}',m[0]>=cstar(x,b),'| steps 1,2,3 over their bounds: '+' '.join(f'{a:.2f}' for a in lo))
            ok&=min(lo)>=1-1e-9
    need('steps 1, 2, 3 of the proof hold in all optimised cases',min(min(a[2:]) for a in allr)>=1-1e-9)
    (g,c),V,B=anneal(4,4,1.,1/.00106,40,'half'); s,tau,lv,G=setup(c,V,B); A0=amat(V,B,s,tau,1.,lv&~G); A1=amat(V,B,s,tau,1.,lv); D=A1-A0
    need('two-line argument: ln Z(A+yB) is even in y',abs(lnZ(A0+.6*D,5.)-lnZ(A0-.6*D,5.))<1e-9)
    # ---- band of the uniform state
    def bloch(k1,k2,chi,x,tri=1.):
        A=np.zeros((6,6),complex)
        for a,b,y in ((0,1,1),(1,2,tri),(2,0,tri),(3,4,1),(4,5,tri),(5,3,tri)): A[a,b]+=2*chi*y
        A[2,5]+=2*x; A[0,3]+=2*x*np.exp(1j*k1); A[1,4]+=2*x*np.exp(1j*k2); return 1j*(A-A.conj().T)
    def chern(chi,x,tri=1.,n=24):
        K=2*np.pi*(np.arange(n)+.5)/n; W=[[np.linalg.eigh(bloch(a,b,chi,x,tri)) for b in K] for a in K]; gap=min(w[0][3]-w[0][2] for r in W for w in r)/2; F=0
        link=lambda p,q: np.linalg.det(p[1][:,:3].conj().T@q[1][:,:3])
        for i in range(n):
            for j in range(n): a,b,c,d=W[i][j],W[(i+1)%n][j],W[(i+1)%n][(j+1)%n],W[i][(j+1)%n]; F+=np.angle(link(a,b)*link(b,c)*link(c,d)*link(d,a))
        return F/2/np.pi,gap
    def model(x,tri=1.):                     # the test of the theorem: sense ordered by a gain, gap, opposite Chern numbers +-1
        cp,gp=chern(1,x,tri); cm,gm=chern(-1,x,tri); return gp>.1 and gm>.1 and round(cp)*round(cm)==-1, f'Chern numbers {cp:+.3f} {cm:+.3f}, smallest |E| {min(gp,gm):.3f}'
    for x in (.5,1.,1.5): a=model(x); need(f'x={x}: two senses, gap, Chern numbers +1 and -1',a[0],a[1])
    a=model(2.2); need('CONTROL trivial band (x = 2.2 > sqrt 3) does not pass',not a[0],a[1])
    a=model(1.,0.); need('CONTROL cells without triangles do not pass',not a[0],a[1])
    a=chern(1,1.)[0],chern(1,1.)[0]; need('CONTROL same sense for both states put in by hand does not pass',round(a[0])*round(a[1])!=-1)
    # ---- parity of the lowest state in the four classes, L = 4
    def pf(A):
        A=A.copy(); n=len(A); s=1.
        for k in range(0,n-1,2):
            p=k+1+np.argmax(abs(A[k,k+1:])); 
            if p!=k+1: A[[k+1,p]]=A[[p,k+1]]; A[:,[k+1,p]]=A[:,[p,k+1]]; s=-s
            s*=np.sign(A[k,k+1]); tau=A[k,k+2:]/A[k,k+1]; A[k+2:,k+2:]+=np.outer(A[k+1,k+2:],tau)-np.outer(tau,A[k+1,k+2:]); A[k,k+2:]=0; A[k+2:,k]=0
        return s
    L=4; V=L*L; B=bonds(L,L); out={}
    one=np.zeros((2*3,2*3)); ref=np.zeros((6*V,6*V)); i=6*np.arange(V)
    for k in range(3): ref[i+k,i+k+3]=-1; ref[i+k+3,i+k]=1          # lowest state of -(i/4) sum 2 a_k a_{k+3}: i a_k a_{k+3} = +1, that is f*f = 1 for all 3V modes
    full=pf(ref)
    for x in (1.,2.2):
        for chi in (1,-1):
            for h in ((0,0),(1,0),(0,1),(1,1)):
                s=np.array([-1 if (h[k] and (v%L if k==0 else v//L)==L-1) else 1 for v,w,k in B]); out[x,chi,h]=pf(amat(V,B,s,np.full(V,chi),x,np.ones(len(B),bool)))*full*(-1)**(3*V)
    need('parity (-1)^N_f of the lowest state, x = 1: -1 in the periodic class, +1 in the other three, for both senses',all(out[1.,c,h]==(-1 if h==(0,0) else 1) for c in (1,-1) for h in ((0,0),(1,0),(0,1),(1,1))))
    need('CONTROL x = 2.2: +1 in all four',all(out[2.2,c,h]==1 for c in (1,-1) for h in ((0,0),(1,0),(0,1),(1,1))))
    # ---- numbers in the count of walls
    q=.075; tot=sum(n*3**(n-1)*q**n for n in range(4,400,2)); need('sum over loops n 3^(n-1) q^n, q = .075, below .004',tot<.004,f'{tot:.5f}'); need('exp(-2.6) < .075',np.exp(-2.6)<.075,f'{np.exp(-2.6):.5f}')
    y=6*np.e*(np.exp(1/33.4)-1); need('T = 33.4 k_m t: 6e(exp(k_m t/T)-1) < 1/2',y<.5,f'{y:.4f}'); c=cstar(1.,1/.00106); need('w/t for both statements at x = 1, m = 2',True,f'{33.4*2*2**.5/.00106:.3g}, with the smallest gain found, {best1:.4f}, in place of c_*: {33.4*2*2**.5*2.6/best1:.3g} (no bound)')
    print('seconds',round(time.time()-t0),'peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6); print('ALL OK' if ok else 'SOMETHING WRONG'); sys.exit(not ok)
