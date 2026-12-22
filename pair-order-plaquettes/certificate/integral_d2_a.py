"""Upper bound for the integral I_2 of the paper, PROGRAM A: average over [0,pi]^2 of g(gamma), g(x)=x_+ sqrt((1+x)/(1-x)): exact counting as in integral_d3_a.py, products of integer polynomials (FLINT), balls for cos, sqrt, log.
Corner [0,D]^2: g<=2^{1/2}(1-gamma)^{-1/2}, 1-gamma>=|q|^2(1-D^2/12)/4, int 1/|q| = 2 D log(1+2^{1/2}), density pi^-2."""
from flint import arb, fmpq, fmpz_poly, ctx
ctx.prec=80; n,b,m=1000000,21,6400; off=2**b; h=[0]*(2*off+1); hm=[0]*(2*off+1); pi=arb.pi()
for i in range(n):
    c=int((arb.cos_pi_fmpq(fmpq(i,n))*off).upper().ceil().unique_fmpz())+off; h[c]+=1
    if i<m: hm[c]+=1
H=(fmpz_poly(h)**2-fmpz_poly(hm)**2).coeffs(); assert sum(int(x) for x in H)==n*n-m*m; tot=arb(0)
for s in range(2*off+1,len(H)):
    w=int(H[s])
    if w: assert w>0 and s<4*off; x=arb(s-2*off)/(2*off); tot+=w*x*((1+x)/(1-x)).sqrt()
D=pi*m/n; r=tot/n**2+arb(8).sqrt()/(1-D*D/12).sqrt()*2*D*(1+arb(2).sqrt()).log()/pi**2
print("A: I_2 <=",r.str(9)); assert r<arb("0.6470"); print("RESULT INT2 A OK: I_2<0.6470")
