"""table F_n(i/16)=int_0^1 t^(2n) exp(-i t^2/16) dt, n=0..9, i=0..576, nearest doubles, for b_form.cpp"""
from flint import arb, ctx
ctx.prec=300
def F(n,x):
    if x==0: return arb(1)/(2*n+1)
    s=t=arb(1)/(2*n+1); k=0                      # exp(-x) sum x^k 2^k/((2n+1)(2n+3)...)
    while k<700: k+=1; t=t*2*x/(2*n+2*k+1); s+=t
    return (-x).exp()*(s+arb(0,1e-60))
with open("f012.h","w") as o:
    o.write("static const double TB[577][10]={\n")
    for i in range(577):
        v=[F(n,arb(i)/16) for n in range(10)]
        for w in v: assert abs(w-arb(float(w)))<w*arb(2)**-52
        o.write("{"+",".join(float(w).hex() for w in v)+"},\n")
    o.write("};\n")
print("RESULT table ok")
