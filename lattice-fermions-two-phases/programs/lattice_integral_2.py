# Certificate, program 2 (integers only, upward rounding; standard library). h(t)=(e^{-t/4}I_0(t/4))^4 is completely monotone, so convex: the trapezoid sum is an upper bound.
K=1500; ONE=1<<K
def up(a,b): return -((-a)//b)
def expm_up(num,den):          # upper bound for e^{-num/den}: 1/(lower sum of e^{+x})
    s=t=ONE; k=0
    while t: k+=1; t=t*num//(den*k); s+=t
    return up(ONE*ONE,s)
def i0_up(num,den):            # upper bound for I_0(num/den)
    s=t=ONE; k=0; n2=num*num; d2=4*den*den
    while True:
        k+=1; t=up(t*n2,d2*k*k); s+=t
        if t<=1 and k*k*d2>4*n2: return s+2*t+2   # remaining ratio below 1/4
def h_up(tn,td):               # t=tn/td, x=t/4
    g=up(expm_up(tn,4*td)*i0_up(tn,4*td),ONE); g2=up(g*g,ONE); return up(g2*g2,ONE)
pts=[(k,16) for k in range(0,64)]+[(k,4) for k in range(16,64)]+[(k,1) for k in range(16,64)]+[(4*k,1) for k in range(16,64)]+[(16*k,1) for k in range(16,151)]
s=0; prev=None
for p in pts:
    v=h_up(*p)
    if prev: (a,b),w=prev; s+=up((v+w)*(p[0]*b-a*p[1]),2*b*p[1])
    prev=(p,v)
T=pts[-1][0]//pts[-1][1]       # tail: c^4*16/T with c^4=(6/(11 pi))^2, pi>3.14159, plus a generous 1e-9 for the exponential part
tail=up(36*16*ONE*10**10,121*314159**2*T)+up(ONE,10**9)
W=s+tail; print('T',T,'trapezoid',s/ONE,'tail',tail/ONE); print('RESULT program 2 W <',W/ONE,'PASS' if W*100<124*ONE else 'FAIL')
