# table of Boys functions F_n(i/8), n=0..13, i=0..320, correctly rounded doubles from ball arithmetic
from flint import arb, ctx
ctx.prec=200
def F(n,x):
    a=arb(2*n+1)/2
    if x==0: return 1/arb(2*n+1)
    return arb(x).gamma_lower(a)/(2*arb(x)**a) if False else (a.gamma()-arb(x).gamma_upper(a))/(2*arb(x)**a)
out=open("boystab.h","w"); out.write("// F_n(i/8) = int_0^1 t^(2n) exp(-i t^2/8) dt, rounded to nearest\nstatic const double FT[321][14]={\n"); mx=0
for i in range(321):
    row=[]
    for n in range(14):
        ctx.prec=400
        v=F(n,arb(i)/8); d=float(v); assert v.rad()<abs(d)*1e-30,(i,n,v); e=abs(v-arb(d))/v; assert e<arb(2)**-53*1.0000001,(i,n); row.append(d.hex())
    out.write("{"+",".join(row)+"},\n")
out.write("};\n"); print("table ok")
