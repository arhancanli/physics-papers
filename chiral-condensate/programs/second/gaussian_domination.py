# Gaussian domination without gauge field, exact determinants; controls with wrong signs (periodic, or without staggered signs). A bond source
# exp(c h_b (M_x-M_y)) is linear in M, so it is a site-dependent mass: E[det(D+m+phi)/det(D+m)] <= exp((1/(2c)) <phi,(-Lap)^{-1} phi>), sum phi = 0, c = 1/N; pion version: phi -> i eps phi
import numpy as np, itertools, sys, time, warnings
warnings.filterwarnings('ignore')  # the linear algebra library of some machines raises floating-point flags without reason; every determinant is checked to be finite
rng=np.random.default_rng(7)
def geom(L,bc,flux=True):
    d=len(L); S=list(itertools.product(*[range(l) for l in L])); ix={s:i for i,s in enumerate(S)}; V=len(S); links=[]
    for s in S:
        for mu in range(d):
            t=list(s); t[mu]=(t[mu]+1)%L[mu]; sg=(-1)**sum(s[:mu]) if flux else 1
            if s[mu]==L[mu]-1: sg*=bc
            links.append((ix[s],ix[tuple(t)],mu,sg))
    eps=np.array([(-1)**sum(s) for s in S]); Lap=np.zeros((V,V))
    for x,y,_,_ in links: Lap[x,x]+=1; Lap[y,y]+=1; Lap[x,y]-=1; Lap[y,x]-=1
    return S,links,eps,Lap,V
def D1(links,V):
    D=np.zeros((V,V))
    for x,y,_,s in links: D[x,y]+=s; D[y,x]-=s
    return D
def hess(G,eps,V):   # <M_x M_y> connected at N=1, scalar and pion quadratic forms for E[..] at second order
    dg=np.diag(G); Ms=np.outer(dg,dg)-G*G.T; np.fill_diagonal(Ms,0); return Ms
print("A. N=1 without gauge field (= every N at beta=infinity), exact determinants; ratio log E/bound must be <=1 (c=1)")
ok=True
for L,bc,fl in [((4,),-1,1),((8,),-1,1),((6,),-1,1),((4,4),-1,1),((6,6),-1,1),((4,6),-1,1),((8,8),-1,1),((4,4,4),-1,1),((4,4,4,4),-1,1),((4,4),1,1),((4,4),-1,0),((8,8),1,1),((4,4,4,4),1,1)]:
    S,links,eps,Lap,V=geom(L,bc,bool(fl)); D=D1(links,V); P=np.linalg.pinv(Lap); out=[]; tops=[]
    for m in (0.02,0.3,1.0):
        K=D+m*np.eye(V); l0=np.linalg.slogdet(K)[1]; G=np.linalg.inv(K); H=hess(G,eps,V); best=[-9,-9]
        w,U=np.linalg.eigh(Lap); T=U[:,1:]/np.sqrt(w[1:]) # maximise <phi,H phi>/<phi,P phi>
        Td=U[:,1:]*np.sqrt(w[1:])
        q=[np.linalg.eigvalsh(Td.T@H@Td)[-1], np.linalg.eigvalsh(Td.T@(-H*np.outer(eps,eps))@Td)[-1]]
        nl=[-9,-9]
        for k in range(120 if V<300 else 15):
            phi=(Td@rng.normal(size=V-1)) if k%2 else np.linalg.eigh(Td.T@H@Td)[1][:,-1]@Td.T
            phi=phi*rng.choice([.1,.3,1,3,8])/np.abs(phi).max()
            for j,f in enumerate((phi,1j*eps*phi)):
                sg,l=np.linalg.slogdet(K+np.diag(f)); assert abs(abs(sg)-1)<1e-9 and np.isfinite(l); r=(l-l0)/(0.5*phi@P@phi) if abs(sg)>0 else -9
                nl[j]=max(nl[j],r)
        tops.append(max(q+nl)); out.append("m=%.2f 2nd-order %.3f %.3f nonlin %.3f %.3f"%(m,q[0],q[1],nl[0],nl[1]))
    print(L,"bc",bc,"flux",fl,"|"," | ".join(out),flush=True)
    ok&=(max(tops)<=1+1e-9) if (bc==-1 and fl) else (max(tops)>1)
print("RESULT Gaussian domination","PASS" if ok else "FAIL","(bound holds with the right signs, is violated by every control)")
