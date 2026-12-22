# Certificate 1 of 2 (ball arithmetic, python-flint, 200 bits). In the output, q is the phase density called varpi in the paper.
# Shown: min q > 0 for the five bond weights at U/J = 1/400, slot lengths (5,7), s = 1.30 (also 1.35 and 1.38). Then four controls, which must be refused.
# hat w(n) = exp(-4u a n^2) <n| exp(k/2 (T+T*) - 4 u k m^2) |0>, u = U/J.
# q(chi) = 1 + 2 sum_{n<8} r_n cos(n chi) + tail >= (value at centre) - (half width) * 2 sum n^2 r_n - 2|tail| on each cell in c = cos(chi); cells are bisected until tight.
from flint import arb, arb_mat, ctx
ctx.prec=200
NM=28; NT=8
def fact(n):
    r=arb(1)
    for j in range(2,n+1): r*=j
    return r
def slot(k,u):
    d=2*NM+1; A=arb_mat(d,d)
    for i in range(d):
        m=i-NM; A[i,i]=-4*u*k*m*m
        if i+1<d: A[i,i+1]=k/2; A[i+1,i]=k/2
    E=A.exp(); out=k**(NM+1)/fact(NM+1)*2              # paths leaving |m|<=NM have more than NM jumps
    return [E[NM+n,NM]+out*arb('0.5','0.5') for n in range(NT)]
def verdict(name,facs,u,s):                            # facs: list of (k,a,slot coefficients); product weight
    num=arb(1)
    for k,a,W in facs: num*=W[0]
    def low(n):                                        # hat w(n) >= (k/2)^n/n! exp(-4u(a+k)n^2)
        den=arb(1)
        for k,a,W in facs: den*=(k/2)**n/fact(n)*(-4*u*(a+k)*n*n).exp()
        return (-s*n*n/2).exp()*num/den
    r=[]
    for n in range(NT):
        den=arb(1)
        for k,a,W in facs: den*=(-4*u*a*n*n).exp()*W[n]
        r.append((-s*n*n/2).exp()*num/den)
    t8,t9,t10=low(NT),low(NT+1),low(NT+2)
    if not(bool(t9<t8/2) and bool(t10/t9<t9/t8)): print("  ",name,"tail not controlled: REFUSED"); return False
    tail=2*t8; lip=2*sum((n*n*r[n] for n in range(1,NT)),arb(0))
    def val(c):
        T0,T1=arb(1),c; v=1+2*r[1]*c
        for n in range(2,NT): T0,T1=T1,2*c*T1-T0; v+=2*r[n]*T1
        return v-2*tail
    best=None; st=[(arb(2*i+1-64)/64,arb(1)/64) for i in range(64)]; cells=0; neg=False
    while st:
        c,h=st.pop(); cells+=1; v=val(c); lb=(v-lip*h).lower()
        if bool(v.upper()<0): neg=True; best=v.upper(); break
        if bool(lb>arb('0.01')) or (bool(lip*h<arb('1e-5')) and bool(lb>0)): best=lb if best is None or bool(lb<best) else best
        elif bool(h<arb('1e-9')): neg=True; best=lb; break
        else: st+=[(c-h/2,h/2),(c+h/2,h/2)]
    print("  ",name,("q <= " if neg else "q >= ")+best.str(6,radius=False),"cells",cells,"REFUSED" if neg else "positive"); return not neg
def run(k1,k2,u,s):
    w1=slot(k1,u); w2=slot(k2,u); z=arb(0)
    ok=verdict("direct inner",[(k1,2*k2,w1)],u,s); ok&=verdict("direct outer",[(k1,2*k2+k1,w1)],u,s)
    for x,y in((z,z),(z,k2),(k2,k2)): ok&=verdict("diagonal a=%s,%s"%(x.str(2,radius=False),y.str(2,radius=False)),[(k2,x,w2),(k2,y,w2)],u,s)
    print("RESULT s",s.str(4,radius=False),"k1",k1.str(4,radius=False),"k2",k2.str(4,radius=False),"U/J",u.str(5,radius=False),"window*J",(4*k1+4*k2).str(5,radius=False),"CERTIFIED" if ok else "REFUSED")
if __name__=="__main__":
    q=lambda a,b=1: arb(a)/arb(b)
    print("theorem"); [run(q(5),q(7),q(1,400),q(x,100)) for x in (130,135,138)]
    print("controls"); 
    for a,b,c,x in ((5,7,q(1,150),130),(2,7,q(1,400),130),(5,4,q(1,400),130),(5,7,q(1,400),120)): run(q(a),q(b),c,q(x,100))
