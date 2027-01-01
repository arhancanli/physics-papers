# Proposition 5 (two bosons, every V) from the relative wave function, and the signature of the bond gate (Lemma 6). No code shared with the other programs.
import numpy as np, sys
ok=True
for d,L in ((1,4),(1,7),(1,40),(2,4),(2,5),(2,12),(2,20),(3,4),(3,6)):
    V=L**d; g=np.indices((L,)*d).reshape(d,-1); k=2*np.pi*g/L; gam=np.cos(k).mean(0); Z=2*d
    nn=np.zeros(V,bool); hop=np.zeros((V,V)); pw=L**np.arange(d-1,-1,-1)
    hop+=5*np.eye(V); hop[np.arange(V),(((-g)%L)*pw[:,None]).sum(0)]-=5.   # bosons: f(z) = f(-z); odd functions are moved up by 10
    for a in range(d):
        for s in (1,-1):
            h=g.copy(); h[a]=(h[a]+s)%L; j=(h*pw[:,None]).sum(0); hop[np.arange(V),j]-=2.; nn[j[0]]=True
    for D in (-8,-3,-1.5,-1.05,-1,-.5,0,.5,1,1.05,1.5,2.2,3.1,8):
        H=hop+np.diag(2*D*nn); H=H[1:,1:]; w,U=np.linalg.eigh(H); f=np.zeros(V); f[1:]=U[:,0]*np.sign(U[:,0].sum()); E=w[0]
        F=np.array([np.dot(np.cos(k[:,q]@g),f) for q in range(V)]); rhs=2*Z*f[pw[0]]*(1+D*gam); den=E+2*Z*gam
        e1=abs(F*den-rhs).max(); e2=den[1:].max(); m=abs(1+D*gam[1:])>1e-9; good=e1<1e-9 and e2<0 and (np.sign(F[1:][m])==-np.sign((1+D*gam[1:])[m])).all() and F[0]>0 and abs(F[1:][~m]).max(initial=0)<1e-9 and f[1:].min()>-1e-12
        ok&=good
        if not good: print('FAILED',d,L,D,'%.1e %.1e %.1e'%(e1,e2,f[1:].min()))
    print('d',d,'L',L,'14 values of V/2t from -8 to 8: formula, E + 2tZ gamma_k < 0 and sign checked for all k != 0',flush=True)
for D in (-1.01,-1,-.3,0,.7,1,1.01):
    pos=[]
    for de in (.01,.3,2.):
        a=np.exp(-2*D*de);c=np.cosh(de);s=np.sinh(de); M=np.array([[0,a,s,c],[a,0,c,s],[s,c,0,1],[c,s,1,0]]); pos.append(int((np.linalg.eigvalsh(M)>1e-12).sum()))
    ok&=(pos==[1,1,1])==(abs(D)<=1); print('gate V/2t = %5.2f: positive eigenvalues of the quadratic form'%D,pos)
print('ALL AS STATED' if ok else 'FAILED'); sys.exit(0 if ok else 1)
