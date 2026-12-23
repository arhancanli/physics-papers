# Lattice integrals, route 2: only exp and cos, in the interval arithmetic of mpmath.
# F(t) = mean of f(k) exp(-t lambda(k)) is replaced by the mean over an m-point grid, which is larger (all Fourier coefficients are >= 0).
# Both are convex in t, so chords on a grid of times give an upper bound; int t^{-1/2}(a+bt)dt is exact; tails as in Section 5.
from mpmath import iv, mpf
iv.dps=20
def grid(m): # points k_j = 2 pi j/m with multiplicity, j = 0..m/2
    return [(1 if j in(0,m//2) else 2, iv.cos(2*iv.pi*j/m)) for j in range(m//2+1)]
def sums(t,G,m):
    p=q=iv.mpf(0)
    for c,co in G: e=c*iv.exp(-2*t*(1-co)); p+=e; q+=e*(1+co)
    return p/m,q/m   # upper bounds for the means of exp and of (1+cos)exp in one direction
def pts(a,b,n,first): r=(mpf(b)/a)**(mpf(1)/n); return ([mpf(0)] if first else [])+[mpf(a)*r**k for k in range(n)]+[mpf(b)]
tot={'I_f':iv.mpf(0),'I_3':iv.mpf(0)}
for P,m in ((pts(mpf(10)**-7,100,2600,True),100),(pts(100,10000,600,False),860)):
    G=grid(m); prev=None
    for t in P:
        t=iv.mpf(t); p,q=sums(t,G,m); F={'I_f':q*q,'I_3':p**3}; r=iv.sqrt(t)
        if prev:
            a,ra,Fa=prev; A=2*(r-ra); Bt=2*(t*r-a*ra)/3
            for k in tot: tot[k]+=Fa[k]*A+(F[k]-Fa[k])/(t-a)*(Bt-a*A)
        prev=(t,r,F)
s=iv.sqrt(iv.pi); U=100
up={'I_f':tot['I_f']/s+2/(iv.pi*s*U),'I_3':tot['I_3']/s+2/s*(s/4)**3/(2*U*U)}
for k,c in (('I_f',iv.mpf(10757)/10000),('I_3',iv.mpf(45536)/100000)): print(f"route 2: {k} <= {float(up[k].b):.8f};  {k} < {float(c.mid):.5g}:", 'PROVED' if up[k].b<c.a else 'NOT PROVED')
