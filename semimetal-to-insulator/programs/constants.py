# Numbers quoted in the paper (interval arithmetic, python-flint).   usage: python3 constants.py
from flint import arb, ctx
ctx.prec=100; BAD=[]
r2=arb(2).sqrt(); r3=arb(3).sqrt()
def par(U,w): D=((arb(U)/2-w)**2-2*w*w).sqrt(); return D,(arb(U)/2+(r2-1)*w)/D
print('threshold 6(1+sqrt2) =',(6*(1+r2)).str(8))
print('U/t | 2 Delta/t | t a(U), a = 8 sqrt3 t^2 C^2/Delta^3 | largest kappa | cells per factor e | static bound 24 sqrt3 L e^{-2k(L-1)} C_k^2/Delta_k (best k of 400) at L = 10, 100, 1000')
for U in (15,16,20,30):
    D,C=par(U,arb(3)); a=8*r3*C*C/D**3; km=(arb(U)/(6*(1+r2))).log(); row=[]
    for L in (10,100,1000):
        best=None
        for i in range(1,400):
            k=km*i/400; Dk,Ck=par(U,3*k.exp()); v=24*r3*L*(-2*k*(L-1)).exp()*Ck*Ck/Dk
            if best is None or v.upper()<best.upper(): best=v
        row.append(best)
    print(U,'|',(2*D).str(6),'|',a.str(5),'|',km.str(4),'|',(1/(2*km)).str(4),'|',' '.join(x.str(3) for x in row))
    if not (D>0 and a>0): BAD.append(U)
print('RESULT ok' if not BAD else 'RESULT FAILED')
