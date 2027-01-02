"""Illustration in floating point, no part of a proof: one face (4 vertices, 4 bonds) of the Hamiltonian H~ of Section 5, in the basis of four oscillators
with at most N quanta together. The passage of a field variable through 2 pi is not in this basis. Prints the lowest excitations in units of omega, the extra
energy of one vertex with spin M/2-1 in units of c1 (two bonds meet there, so about 2), and for comparison the same face without carriers."""
import numpy as np, itertools, resource
def one(D,kap):
    a=np.diag(np.sqrt(np.arange(1,D)),1); x=a+a.T; w,U=np.linalg.eigh(x); return x,(a-a.T)/(2j*kap),(U*np.exp(-1j*kap*w))@U.T
def H(lam,om,M,de,N,label=False):
    kap=(2*lam)**-.5; x,E,tau=one(60,kap); cut=N+1; c=lambda m:m[:cut,:cut]; st=[s for s in itertools.product(range(cut),repeat=4) if sum(s)<=N]; S=np.array(st); n=len(S); a0,a1=M*de,M*(1-de)
    def op(d):
        R=np.ones((n,n),complex)
        for b in range(4): m=c(d[b]) if b in d else np.eye(cut); R*=m[np.ix_(S[:,b],S[:,b])]
        return R
    h=np.zeros((n,n),complex)
    for b in range(4):
        h+=op({b:E@E})/(2*lam)
        for e in range(4): h+=(lam/(2*om**2))*kap**2*(op({b:x@x}) if e==b else op({b:x,e:x}))
    lin=lambda v:{v:1.,(v-1)%4:-1.}                                  # charge at v = field on the bond that leaves minus field on the bond that arrives
    for b in range(4):
        X,Y=b,(b+1)%4
        for T,A,B in ((tau,(a0,-1),(a1,1)),(tau.conj().T,(a1,1),(a0,-1))):
            A0=A[0]-(label and X==0); B0=B[0]-(label and Y==0)
            terms=[(A0*B0,{})]+[(A[1]*B0*v,{e:1}) for e,v in lin(X).items()]+[(A0*B[1]*v,{e:1}) for e,v in lin(Y).items()]
            for e,v in lin(X).items():
                for f,w in lin(Y).items(): terms.append((A[1]*B[1]*v*w,{e:2} if e==f else {e:1,f:1}))
            for cf,pw in terms:
                d={e:(E if k==1 else E@E) for e,k in pw.items()}; d[b]=(d[b]@T) if b in d else T; h-=lam/(2*a0*a1)*cf*op(d)
    return h
print('one face without carriers: frequency of the field 2 (in inverse lattice spacings)')
for name,M,g2,t,ds in (('I',1e4,25/9,9/455000,(.35,.5)),('II',13334.,2.5,8000/(3*13334.**2),(.25,.5))):
    for de in ds:
        om=(2*g2*t*M*M*de*(1-de))**.5; lam=om/g2; c1=t*M/om; r=[]
        for N in (6,7):
            e=np.linalg.eigvals(H(lam,om,M,de,N)); e=e[np.argsort(e.real)]; f=np.linalg.eigvals(H(lam,om,M,de,N,True)).real.min(); r.append((e[1:5]-e[0]).real)
        print(name,'delta %.2f omega %.2f lambda %.2f: excitations/omega'%(de,om,lam),np.round(r[1],5),' 1-1/(8 lambda) = %.5f'%(1-1/(8*lam)),' change from 6 to 7 quanta %.1e'%abs(r[1]-r[0]).max(),' orbital %.3f c1'%((f-e[0].real)/c1),flush=True)
print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
