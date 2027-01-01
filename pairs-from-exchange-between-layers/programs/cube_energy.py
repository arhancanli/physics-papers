# lower bound e_low(D) for the largest eigenvalue per rung of sum_b (S1S1'+S2S2'-D S3S3') on the cubic torus (L even):
# product over 2x2x2 cubes of one real state chi, rounded to integers, evaluated in exact rational arithmetic.
import numpy as np, sys
from fractions import Fraction as Fr
def setup():
    idx=np.arange(256); bits=(idx[:,None]>>np.arange(8))&1
    bonds=[(i,i^(1<<a)) for i in range(8) for a in range(3) if i<i^(1<<a)]
    return idx,bits,bonds
def apply(vec,Dn,Dd,idx,bits,bonds):   # returns 4*Dd*(H_in vec) for integer vec, and sum_i 2 S1_i vec
    out=np.zeros(256,dtype=object)
    for i,j in bonds:
        d=bits[:,i]!=bits[:,j]; fl=idx^(1<<i)^(1<<j)
        out+=np.where(d,2*Dd*vec[fl],0)+np.where(d,Dn,-Dn)*vec
    s=sum(vec[idx^(1<<i)] for i in range(8)); return out,s
def elow(D,scale=10**6):
    idx,bits,bonds=setup(); H=np.zeros((256,256)); S=np.zeros((256,256))
    for i,j in bonds:
        for s in idx:
            if bits[s,i]!=bits[s,j]: H[s,s^(1<<i)^(1<<j)]+=.5; H[s,s]+=float(D)/4
            else: H[s,s]-=float(D)/4
    for i in range(8):
        for s in idx: S[s,s^(1<<i)]+=.5
    m=.4
    for _ in range(300):
        w,V=np.linalg.eigh(H+2*12*m/8*S); x=V[:,-1]; m=abs(x@S@x)/8
    x=x*np.sign(x.sum()); iv=np.array([int(round(a*scale)) for a in (x+x[255-idx])/2],dtype=object)
    Hv,s=apply(iv,D.numerator,D.denominator,idx,bits,bonds)
    nn=int(sum(iv*iv)); Ein=Fr(int(sum(iv*Hv)),4*D.denominator*nn); mm=Fr(int(sum(iv*s)),16*nn)
    # sites of a cube are equivalent up to rounding: use the worst product of the means, site by site
    ms=[Fr(int(sum(iv*iv[idx^(1<<i)])),2*nn) for i in range(8)]
    return (Ein+12*min(ms)**2)/8
if __name__=="__main__":
    for D in [Fr(0),Fr(5,6),Fr(9,10),Fr(1)]:
        e=elow(D); print("D=%s e_low=%.6f  (product state 0.75)"%(D,float(e)))
