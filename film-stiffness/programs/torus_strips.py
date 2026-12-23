"""Classical rotors (U = 0, K = J/T): exact transfer matrices in the charge basis.
Tests Lemma 3.1 (doubling of the torus), the recursion (3.4), and Lemmas 2.1(d), 5.5 (two terminals) on strips.
Charges are cut at |n| <= N; N is large enough here (see the control, where it is not)."""
import numpy as np, itertools, math, sys
from scipy.special import iv
CUT={1:16,2:11,3:7,4:5}
def states(L,N): return np.array(list(itertools.product(range(-N,N+1),repeat=L)))
def bond_matrix(S,K,ring):
    """exp(K sum cos(th_i-th_{i+1})) between charge states; ring: L bonds (loops and double bonds allowed), otherwise a chain"""
    L=S.shape[1]; n=len(S)
    if L==1: return np.eye(n)*(math.exp(K) if ring else 1.0)
    P=np.cumsum(S,axis=1).astype(np.int32); c=[P[:,i][:,None]-P[:,i][None,:] for i in range(L-1)]   # equal total charge, so c_L = 0
    big=int(max(np.abs(x).max() for x in c))+20; tab=iv(np.arange(big),K)
    out=np.zeros((n,n))
    for m in (range(-14,15) if ring else (0,)):
        f=tab[abs(m)]*tab[np.abs(c[0]+m)] if ring else tab[np.abs(c[0])]
        for x in c[1:]: f=f*tab[np.abs(x+m)]
        out+=f
    return out
def sectors(L,N,K,ring):
    S=states(L,N); Q=S.sum(1)
    for q in range(L*N+1):
        s=S[Q==q]; yield q,np.prod(iv(np.abs(s),K),axis=1),bond_matrix(s,K,ring)
def spectrum(L2,K,N):
    ev={}
    for q,D,V in sectors(L2,N,K,True):
        h=np.sqrt(D); ev[q]=np.clip(np.linalg.eigvalsh(h[:,None]*V*h[None,:]),0,None)
    return ev
def law(ev,L1):
    t={q:(e**L1).sum() for q,e in ev.items()}; Z=t[0]+2*sum(v for q,v in t.items() if q)
    return Z,{q:v/Z for q,v in t.items()}
odd=lambda p:2*sum(v for q,v in p.items() if q%2)
non=lambda p:1-p[0]
mod3=lambda p:2*sum(v for q,v in p.items() if q%3)
bad=0; count=0
def chk(name,l,r,tol=1e-9):
    global bad,count
    count+=1
    if not l<=r+tol*(1+abs(r)): bad+=1; print("VIOLATION",name,l,r)
def KG(t): q=np.arange(-600,601); w=np.exp(-t*q*q); return (q*q*w).sum()/w.sum()
def strip(M,N,K,ns):
    """law of the current between two walls: n bonds, M rows with free ends"""
    sec=list(sectors(M,N,K,False)); out={}
    for n in ns:
        P={}
        for q,D,V in sec:
            v=D.copy()
            for _ in range(n-1): v=D*(V@v)
            P[q]=v.sum()
        Z=P[0]+2*sum(v for q,v in P.items() if q); out[n]={q:v/Z for q,v in P.items()}
    return out
def two_terminals(p):
    g=p[1]/p[0]; EW=2*sum(q*q*v for q,v in p.items()); w=KG(-math.log(g))-EW
    for q in range(1,max(q for q in p if p[q]>1e-11)): w=max(w,g*g*(p[q]/p[0])**2-p[q+1]*p[q-1]/p[0]**2)
    R=lambda y:p[0]+2*sum(v*math.cos(q*y) for q,v in p.items() if q)
    for x in np.linspace(.1,math.pi,9): w=max(w,R(x)-1+g/(1+g)*(1-math.cos(x)),R(x)**4-R(2*x))
    return w
if len(sys.argv)>1 and sys.argv[1]=="control":
    w=two_terminals(strip(4,3,2.0,(1,))[1]); print("cut-off 3, M=4, K=2, n=1: largest violation %.3g"%w)
    print("RESULT",("OK" if w<1e-8 else "FAIL")); sys.exit(0 if w<1e-8 else 1)
sym=0
for K in (0.2,0.5,0.8,1.0,1.12,1.5,2.0):
    E={b:spectrum(b,K,CUT[b]+(K>=1.5)) for b in (1,2,3,4)}
    P={(a,b):law(E[b],a) for a in (1,2,3,4,6,8) for b in (1,2,3,4)}
    s=max([abs(math.log(P[(a,b)][0]/P[(b,a)][0])) for a in (1,2,3,4) for b in (1,2,3,4)]); sym=max(sym,s); print("K=%.2f  largest |log Z(a,b)-log Z(b,a)| (error of the cut-off): %.1e"%(K,s)); chk("exchange of directions",s,1e-3)
    for a in (1,2,3,4):
        for b in (1,2,3,4):
            Z,p=P[(a,b)]; Z2,p2=P[(2*a,b)]; k=Z2/Z**2; chk("(a)",1-2*odd(p),k)
            for f in (odd,non,mod3): chk("(b)",f(p2),f(p)**2/(2*k))
            g=p[1]/p[0]
            for x in np.linspace(.2,math.pi,7): chk("twist angle",p[0]+2*sum(v*math.cos(q*x) for q,v in p.items() if q),1-g/(1+g)*(1-math.cos(x)))
            if b<=2:
                Z3,p3=P[(a,2*b)]; k2=Z3/Z**2
                for f in (odd,non,mod3): chk("(c)",f(p3),(1-(1-f(p))**2)/k2)
            if a==b<=2:
                d,d2=odd(p),odd(P[(2*a,2*a)][1])
                if d<1/6: chk("recursion",d2,d*d/(1-6*d))
                if a==2: print("K=%.2f  P_2(odd)=%.4f  P_4(odd)=%.4f  Z ratio=%.4f  R(pi)=%.4f"%(K,d,d2,k,1-2*d))
print("torus: checks",count,"violations",bad)
for K in (0.4,0.8,1.12,2.0):
    for M in (1,2,3,4):
        for n,p in strip(M,CUT[M],K,(1,2,3,4,6)).items(): chk("two terminals K=%g M=%d n=%d"%(K,M,n),two_terminals(p),1e-10)
print("strips done: checks",count,"violations",bad)
for L in (2,3,4):
    lo,hi=.3,1.3
    for _ in range(14):
        m=(lo+hi)/2; lo,hi=(m,hi) if odd(law(spectrum(L,m,{2:7,3:5,4:4}[L]),L)[1])<1/7 else (lo,m)
    print("L=%d: P_L(odd) < 1/7 for K < %.4f, that is T/J > %.3f (floating point)"%(L,lo,1/lo))
print("checks",count,"violations",bad); print("RESULT","OK" if bad==0 else "FAIL"); sys.exit(bad>0)
