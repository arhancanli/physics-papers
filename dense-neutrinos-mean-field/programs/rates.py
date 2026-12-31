# Numbers of Section 8: rate R and the time covered by the theorem for supernova values. Plain arithmetic.
import math
GF=1.1663788e-11; hc=1.973269804e-11; hb=6.582119569e-22; F=2; c=2.99792458e10     # MeV^-2, MeV cm, MeV s, flavours, cm/s
R0=8+4*math.sqrt(12); print('R = (8 + 4 sqrt 12) F g rho_c = %.3f F g rho_c, g = 2 sqrt2 G_F; two flavours: R = %.2f (rho_c/n) mu_nu'%(R0,2*R0*F)); ways=0
for i in range(3):                                                                 # contractions of (d c c)' with (c* c* d*): i of the c, j of the d
    for j in range(2): ways+=math.comb(2,i)**2*math.factorial(i)
print('contractions of (d c c)\' with c* c* d*: %d, complete ones 2, others %d'%(ways,ways-2)); eps=GF*100; lg=math.log(1/eps); print('P = 10 MeV: eps = %.3e, log(1/eps) = %.2f'%(eps,lg)); rc=30**3/(6*math.pi**2); ok=ways==14 and abs(2*R0*F-87.4)<.1
lum=lambda r:1e52/(15*1.602176634e-6)/(4*math.pi*r*r*c)*hc**3
print('cut-off 30 MeV: rho_c = %.1f MeV^3 = %.3g cm^-3'%(rc,rc/hc**3))
for nm,n in (('neutrinosphere, thermal, T=4 MeV',.75*1.2020569/math.pi**2*64),('50 km, 1e52 erg/s, 15 MeV',lum(5e6)),('100 km',lum(1e7))):
    m=math.sqrt(2)*GF*n; R=2*R0*F*rc/n; print('%-34s n = %.2e cm^-3  1/mu_nu = %.4f ns  R/mu_nu = %.2e  time (1/R) log(1/eps) = %.1e flavour times = %.1e ns   P/mu_nu = %.1e'%(nm,n/hc**3,hb/m*1e9,R,lg/R,lg/R*hb/m*1e9,10/m)); ok&=lg/R<4e-3
print('RESULT ok' if ok else 'RESULT FAIL')
