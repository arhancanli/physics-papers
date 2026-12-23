# crossings of <W^2> (= stiffness L^(d-2) beta / J at beta ~ L) and of S/L^2 between sizes; quadratic fit of log W2 in r (a first version fitted a line through 3 points: wrong by 0.04 in d=2); Trotter extrapolation in e^2 (k=4,8)
import re,sys,os,numpy as np
D={}
for f in sys.argv[1:]:
    for l in open(f):
        m=re.match(r'd (\d) L (\d+) M (\d+) beta \S+ r (\S+)  W2 (\S+) (\S+)  N2 (\S+) (\S+)  S (\S+) (\S+)',l)
        if m: d,L,M=map(int,m.groups()[:3]); r,w,dw,n,dn,s,ds=map(float,m.groups()[3:]); D.setdefault((d,M//L,L),[]).append((r,w,dw,n,dn))
rng=np.random.default_rng(1); R={}
for d in (2,3):
    for k in (4,8,6):
        Ls=sorted(L for (a,b,L) in D if (a,b)==(d,k))
        for i in range(len(Ls)):
            for j in range(i+1,len(Ls)):
                A,B=[np.array(sorted(D[(d,k,L)])) for L in (Ls[i],Ls[j])]
                if len(A)<3 or len(B)<3: continue
                for q,nm in ((1,'W2'),(3,'N2')):
                    c=[]
                    for t in range(400):
                        g=0 if t==0 else 1; dg=min(2,len(A)-1); x0=A[:,0].mean()
                        pa,pb=[np.polyfit(X[:,0]-x0,np.log(X[:,q]+g*X[:,q+1]*rng.normal(size=len(X))),2) for X in (A,B)]
                        z=np.roots(pa-pb); z=z[np.abs(z.imag)<1e-9].real; c.append(x0+z[np.argmin(np.abs(z))] if len(z) else np.nan)
                    R[(d,k,Ls[i],Ls[j],nm)]=(c[0],np.nanstd(c)); y=np.log(B[:,q]/A[:,q]); s=[A[m,0]+y[m]/(y[m]-y[m+1])*(A[m+1,0]-A[m,0]) for m in range(len(y)-1) if y[m]>0>=y[m+1]]; print(f'  linear between neighbours: {s[0]:.4f}' if s else '  no sign change in the range',end='  ')
                    print(f'd={d} k={k} L={Ls[i]},{Ls[j]} {nm} crossing r={c[0]:.4f} +- {np.nanstd(c):.4f}  U/J={2*c[0]:.3f}')
for (d,k,a,b,nm),(c,e) in R.items():
    if k==8 and (d,4,a,b,nm) in R:
        c4,e4=R[(d,4,a,b,nm)]; x=c+(c-c4)/3; print(f'  e->0: d={d} L={a},{b} {nm} r={x:.4f} +- {np.hypot(4/3*e,e4/3):.4f}  U/J={2*x:.3f}')
m={d:np.mean([2*(c+(c-R[(d,4,a,b,nm)][0])/3) for (f,k,a,b,nm),(c,e) in R.items() if f==d and k==8 and (d,4,a,b,nm) in R]) for d in (2,3)}
ok=abs(m[2]-5.73)<.06 and abs(m[3]-10.13)<.05; print('mean of the extrapolated crossings: d=2 %.3f (paper 5.73(6)), d=3 %.3f (paper 10.13(5))'%(m[2],m[3]))
print('RESULT within the brackets of the paper' if ok else 'FAILED'); sys.exit(0 if ok else 1)
