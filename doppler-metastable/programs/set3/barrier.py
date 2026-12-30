import math
def B(th,eps):   # closed form, d=3
    A=2*th;K=1+A*A;q=3*K*K-4
    f=math.atan(math.sqrt(q)/2)/math.sqrt(q) if q>0 else (.5 if q==0 else math.atanh(math.sqrt(-q)/2)/math.sqrt(-q))
    return 3*A*K/(2*eps)*f
def Bd(a,b,d=3,L=None):  # finite eps integral 2|F|/D (diffusion estimate with the exact rates)
    L=L or 3000*b;n=400000;s=0;c0=a*a+b*b
    for i in range(n):
        y=(i+.5)/n;x=L*y**3;w=3*L*y*y/n
        Q=((x+a)**2+b*b)*((x-a)**2+b*b)
        s+=2*4*a*x/Q/((4/3)*2*(x*x+c0)/Q+(d-1)/3*2/c0)*w
    return s
if __name__=="__main__":
    for th in(.05,.1,.25,.5,1,2,5): print(th,"eps*B=",round(B(th,1),4), "sqrt3 pi/4*2th=",round(math.sqrt(3)*math.pi/4*2*th,3))
    for e in(.3,.27,.25,.2,.15,.12,.1,.08,.07,.06,.05,.04,.03): b=1/(2*e);print(e,"B closed",round(B(.5,e),2),"B int",round(Bd(b+.5,b),2))
