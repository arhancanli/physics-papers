# J by direct lattice sums (floating point), L^4 and N x L^3, extrapolated; and boxes with unbounded ratio of the sides, for which the sums do not converge
import numpy as np
def J(Ls):
    a=[np.cos(2*np.pi*np.arange(l)/l) for l in Ls]; s=0; 
    for x in a[0]:
        C=(x+a[1][:,None,None]+a[2][None,:,None]+a[3][None,None,:])/4; A=np.abs(C); k=A<1-1e-12; s+=(A[k]/(1-A[k])).sum()
    return s/np.prod(Ls)
j=[J((L,)*4) for L in (16,32,64)]; print("L^4:",np.round(j,6),"extrapolated",round(j[2]+(j[2]-j[1])/3,6),"bound of the paper 0.683850")
ok=j[2]+(j[2]-j[1])/3<=0.68385
for nt in (4,6,8,12):
    k=[J((nt,L,L,L)) for L in (32,64,128)]; e=2*k[2]-k[1]; print("Nt",nt,np.round(k,6),"extrapolated 1/L",round(e,6),"(3/8)J",round(.375*e,5)); ok&=nt<8 or e<=0.714643
print("long box 256 x 4^3:",round(J((256,4,4,4)),4)," 1024 x 4^3:",round(J((1024,4,4,4)),4),"(no limit without a condition on the shape)")
print("RESULT lattice sums","PASS" if ok else "FAIL")
