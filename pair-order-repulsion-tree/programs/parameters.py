"""Arithmetic of the parameters of the tree (logarithms, 400 levels) and the estimate of the couplings.  Not needed for the proof: the text gives the exponents.
p_k = p_(k-1)^(27/26), lam_k = p_k^-7, eps_k^2 = p_(k-1)^(1/8) lam_(k-1)^2, m_k = p_(k-1)^(1/8)."""
import math
r=27/26
def lse(a,b): m=max(a,b); return m+math.log(math.exp(a-m)+math.exp(b-m))
for lp0 in (math.log(1e12),math.log(1e30)):
    lp=lp0; N=lp0; size=[]; con=[]; dec=[]
    for k in range(1,400):
        q=lp; lp=q*r; m=q/8+math.log1p(math.exp(-q/8)); N=lse(m+N,lp); eps=q/16-7*q      # natural logarithms; m_k <= p^(1/8)+1; N = number of squares in B_k
        size.append(N-4*lp); dec.append(-eps/(4*lp/3))
        con.append(max(m+2*eps-(-14*lp+lp-q/4), m+eps-(-6*lp), (-14*lp+lp-q)-(-14*q)))      # the three comparisons of Section 5
    print("ln p0 = %.1f: max over levels of ln(|B_k|/p_k^4) = %.2f; max ln of the constants in (5.3) and of lam_k^2 p_k/p_(k-1) against lam_(k-1)^2: %.2f; decay exponent of the links >= %.3f; ln|B_k|/ln p_k -> %.4f"%(lp0,max(size),max(con),min(dec),N/lp))
# estimate: loss of one link 1-Re<a* a'>/(4 beta beta') = .67 A^(-1/2) (test_grains.py), A_k = p_(k-1)^(1/8); triangle inequality along the longest path: 2 sum_k (2*.67)^(1/2) A_k^(-1/4) < 2^(1/2)
f=lambda d: 2*(2*.67)**.5*sum(10**(-d*r**j/32) for j in range(2000))
d=1.
while f(d)>=2**.5: d+=.1
print("ESTIMATE (not proved): p_0 about 10^%.0f, lam_0 = p_0^-7 about 10^-%.0f"%(d,7*d)); print("RESULT parameters done")
