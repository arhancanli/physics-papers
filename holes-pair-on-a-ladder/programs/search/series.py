"""certificates along a ray (J_l, J_r) = J (1, ratio) at fixed hoppings. For every interval one common B and lam; both ends get a file.
args: ratio tr J1,J2,... k n1 lam prefix ; the bound is concave between the ends (see claim), so the checks at the ends prove the interval"""
import sys,pickle,time; from big import *; from mkcone import make; from hole import Hole; from lti import LTI0,h0
from cone import refine,flip; from wit import witness
def ehf(P,j=6):
    r=[]
    for n1 in (j,j-1): R=Ring(n1,P[2]); R.Pi=R.Pi[2:]; H={S:Hwin0(n1,S,P[2],P[3]) for S in R.Ss}; e,x=R.low(H); e,x,_=refine(R,H,x); r.append(e)
    return round((r[0]-r[1])/2+1.2e-7,9)
def e1(P,k,n1,ehat,sched=((20,80),(100,100),(500,150),(3000,200),(15000,200))):
    L=LTI0(k); lo,v=L.solve(h0(k,P[2],P[3]),it=300,betas=(100,1000,8000)); H=Hole(k,n1,*P); val,v=H.solve(H.start(L.unpack(v)),sched,ehat,log=False)
    Y=H.unY(v[:H.ny]); X1=H.unX(v[H.ny:]); lo=min(np.linalg.eigvalsh(M)[0] for M in H.windows(Y,X1).values()); cT=k*lo-(1e-8 if k<=4 else 4e-6); A=H.blockA(Y); mu,W,z=witness(H.R,A,3e-7,log=True)
    return dict(k=k,n1=n1,Y=Y,X1=X1,cT=cT,muo=mu,Wo=W),cT+mu-(2*n1+1)*ehat,z
def pairW(P,B,w,ehat,lam,c2,s=None):
    """W for the pair check; asks for energy - 2n ehat = g > 0"""
    s=s or Big(w,list(P)); N,D=s.KD(B); A={S:s.H[S]-lam*(N[S]-c2*D[S]) for S in s.R.Ss}; s.D={}; mu=2*s.k*ehat
    e,x,_r=low2(s.R,A,x=s.x0,m=6,tol=1e-11,it=400); g=(e-mu)*.9; assert g>0,g
    _,W,z=witness(s.R,A,g,x=x,log=True); return W,z
def c2at(P,B,w,ehat,lam):
    s=Big(w,P); (c,l),N,D=c2find(s,B,0,ehat,[lam]); return round(c,5)
if __name__=="__main__":
    a=sys.argv; ratio,tr=float(a[1]),float(a[2]); Js=[float(x) for x in a[3].split(",")]; k,n1=int(a[4]),int(a[5]); lam=float(a[6]); pre=a[7]; w=4; pts={}
    pr=lambda J:(1.0,tr,round(J,6),round(ratio*J,6))
    for J in Js: P=pr(J); eh=ehf(P); d,v,z=e1(P,k,n1,eh); pts[J]=(P,eh,d,v); print("point",P,"ehat",eh,"E1-E0 >= %.6f slack %.1e"%(v,z),flush=True)
    for a_,b_ in zip(Js[:-1],Js[1:]):
        s=Big(w,list(pr((a_+b_)/2))); e,B,rn=s.run(maxit=60,log=False); 
        for J in (a_,b_):
            P,eh,d,v=pts[J]; c=c2at(list(P),B,w,eh,lam); W,z=pairW(P,B,w,eh,lam,c); f="../logs/%s_%s_%s_at_%s.pkl"%(pre,a_,b_,J); C=dict(P=P,ehat=eh,jhat=6,B=B,w=w,lam=lam,c2=c,W=W); C.update(d); pickle.dump(C,open(f,"wb")); print("file",f,"c2",c,"binding >= %.5f"%(2*v-c),"slack %.1e"%z,flush=True)
