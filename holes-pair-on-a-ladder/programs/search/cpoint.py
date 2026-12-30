"""certificate at one point: tr Jl Jr k n1 lam-list out"""
from series import *
a=sys.argv; tr,Jl,Jr=map(float,a[1:4]); P=(1.0,tr,Jl,Jr); k,n1=int(a[4]),int(a[5]); eh=ehf(P); d,v,z=e1(P,k,n1,eh,sched=((20,80),(100,100),(500,150),(3000,250),(15000,250))); s=Big(4,list(P)); e,B,rn=s.run(maxit=60,log=False); (c,l),N,D=c2find(s,B,e,eh,[float(x) for x in a[6].split(",")]); c=round(c,5); W,z2=pairW(P,B,4,eh,l,c,s)
C=dict(P=P,ehat=eh,jhat=6,B=B,w=4,lam=l,c2=c,W=W); C.update(d); pickle.dump(C,open(a[7],"wb")); print("CERT",P,"k",k,"E1 %.5f slack %.0e | trial %.5f c2 %.5f lam %g slack %.0e | binding >= %.5f"%(v,z,e,c,l,z2,2*v-c),"rss %.0f MB"%rss(),flush=True)
