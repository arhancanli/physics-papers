# n holes: energies E_n - E_0 - nU/2 found by a search (pieces p x q and discs of removed heavy particles, then local search) on the torus L = 20. Floating point.
# Upper values from trial patterns, NO bounds; no part of the proof. usage: many.py U1,U2,.. NMAX
import numpy as np, sys, math
L=20; N=L*L; ix=lambda x,y:(x%L)*L+y%L; A=np.zeros((N,N))
for x in range(L):
    for y in range(L):
        for q in (ix(x+1,y),ix(x,y+1)): A[ix(x,y),q]=A[q,ix(x,y)]=1
ev=np.linalg.eigvalsh(A); ch=np.array([1. if (x+y)%2 else -1. for x in range(L) for y in range(L)]); nm=int(sys.argv[2])
def en(s,U):
    w=np.linalg.eigvalsh(np.diag(U/2*s)-A); nl=int((s<0).sum()); cs=np.cumsum(w); W=N-nl; E0=-.5*np.sqrt(ev**2+U*U/4).sum()-U*N/4
    return np.array([cs[nl-n-1]-U/2*W-E0 for n in range(nm+1)]),nl
for U in map(float,sys.argv[1].split(',')):
    best=[(9e9,None)]*(nm+1); sh=[]
    for p in range(1,7):
        for q in range(1,p+1): sh.append([(i+j,i-j) for i in range(p) for j in range(q)])
    for cx,cy in ((0,1),(0.5,0.5),(0,0),(.5,0)):
        for r2 in np.arange(.5,28,1.): sh.append([(x,y) for x in range(-7,8) for y in range(-7,8) if (x+y)%2==1 and (x-cx)**2+(y-cy)**2<=r2])
    sh.append([(0,1),(1,0),(1,2)])
    seen=set()
    for c in sh:
        if not c: continue
        par=(c[0][0]+c[0][1])%2; s=ch.copy()
        for x,y in c: s[ix(x+9,y+9+(0 if (18+par)%2 else 1))]=-1
        k=s.tobytes()
        if k in seen: continue
        seen.add(k); e,_=en(s,U)
        for n in range(1,nm+1):
            if e[n]<best[n][0]: best[n]=(e[n],s.copy())
    for n in range(1,nm+1):   # local search: single flips next to the patch
        for _ in range(3):
            s=best[n][1]; lim=[i for i in range(N) if s[i]!=ch[i] or any(s[ix(i//L+a,i%L+b)]!=ch[ix(i//L+a,i%L+b)] for a in (-1,0,1) for b in (-1,0,1)) or any(s[ix(i//L+a,i%L+b)]!=ch[ix(i//L+a,i%L+b)] for a,b in ((2,0),(-2,0),(0,2),(0,-2)))]
            imp=False; base=best[n][0]
            for i in lim:
                z=s.copy(); z[i]*=-1; e,_=en(z,U)
                for m in range(1,nm+1):
                    if e[m]<best[m][0]-1e-10: best[m]=(e[m],z.copy()); imp=imp or m==n
            if not imp: break
    e=[0]+[b[0] for b in best[1:]]
    k=2*np.pi*(np.arange(400)+.5)/400; eps=np.sort((-2*np.cos(k)[:,None]-2*np.cos(k)[None,:]).ravel()); cum=np.cumsum(eps)/eps.size; rho=np.arange(1,eps.size+1)/eps.size
    e0=-.5*np.sqrt(eps**2+U*U/4).mean()-U/4; mask=rho<.995; h=(cum-U/2*rho-e0)[mask]/(1-rho[mask]); hi=h.min(); r=rho[mask][h.argmin()]
    print(f"U={U:g} E_n/n:",' '.join(f"{e[n]/n:.4f}" for n in range(1,nm+1)),f"| empty region without surface: {hi:.4f} at light density {r:.3f}")
    print("   removed heavy:",[int((ch-b[1]).clip(0).sum()/2) for b in best[1:]],"added heavy:",[int((b[1]-ch).clip(0).sum()/2) for b in best[1:]]," 2E1-E2:",round(2*e[1]-e[2],4)," E1+E3-2E2:",round(e[1]+e[3]-2*e[2],4)," 2E2-E4:",round(2*e[2]-e[4],4)," E1+E2-E3:",round(e[1]+e[2]-e[3],4),flush=True)
print('RESULT many done OK')
