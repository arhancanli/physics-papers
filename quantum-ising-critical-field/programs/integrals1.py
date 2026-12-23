# Lattice integrals, route 1: rigorous integration of Bessel functions in ball arithmetic (Arb, through python-flint) and the tail bounds of Section 5.
from flint import arb, acb, ctx, fmpq
ctx.prec=64
def integ(F,U): # (2/sqrt pi) int_0^U F(2u^2) du; b0, b1 below are exp(-z) I_0(z), exp(-z) I_1(z)
    tot=acb(0); br=[0,1,2,4]
    while br[-1]<U: br.append(2*br[-1])
    for a,b in zip(br[:-1],br[1:]): tot+=acb.integral(lambda u,_:F(2*u*u),a,b,abs_tol=arb(10)**-9,rel_tol=arb(10)**-9)
    return (tot*2/arb.pi().sqrt()).real
b0=lambda z:z.bessel_i(acb(0),scaled=True); b1=lambda z:z.bessel_i(acb(1),scaled=True); pi=arb.pi(); s=pi.sqrt()
V={'I_f':(integ(lambda z:(b0(z)+b1(z))**2,1024),2/(pi*s*1024),fmpq(10757,10000)), 'I_3':(integ(lambda z:b0(z)**3,256),2/s*(s/4)**3/(2*256*256),fmpq(45536,100000)), 'I_2':(integ(lambda z:b0(z)**2,4096),s/(8*4096),fmpq(64293,100000))}
for k,(v,t,c) in V.items():
    lo,up=v,v+t; print(f"route 1: {k} in [{float(lo.lower()):.8f}, {float(up.upper()):.8f}];  {k} < {c}:", 'PROVED' if up<arb(c) else 'NOT PROVED')
g2=1/(V['I_2'][0]+V['I_2'][1])**2; g3=1/(V['I_3'][0]+V['I_3'][1])**2
print(f"route 1: infrared bound with <X> <= 1 alone: g_c >= {float(g2.lower()):.4f} (d=2), {float(g3.lower()):.4f} (d=3)")
