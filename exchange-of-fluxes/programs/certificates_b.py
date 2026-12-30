# polynomials, moments and trial vector, program B, written separately: Bernstein subdivision, closed formula, path sums on the infinite lattice, complex basis. Standard library only
import json, os, sys
from fractions import Fraction as Q
DATA=sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),"data")
from math import comb
res=[]
P=json.load(open(DATA+"/polynomials.json")); p=[Q(*t) for t in P["p"]]; q=[Q(*t) for t in P["q"]]
def positive(c,a,b,depth=0):          # polynomial sum c_k x^k > 0 on [a,b] by Bernstein coefficients
    n=len(c)-1; s=[sum(c[j]*comb(j,k)*a**(j-k) for j in range(k,n+1))*(b-a)**k for k in range(n+1)]
    B=[sum(Q(comb(i,k),comb(n,k))*s[k] for k in range(i+1)) for i in range(n+1)]
    if min(B)>0: return True
    if B[0]<=0 or B[-1]<=0 or depth>40: return False
    m=(a+b)/2; return positive(c,a,m,depth+1) and positive(c,m,b,depth+1)
up=[Q(0)]*13; lo=[Q(0)]*13
for k in range(7): up[2*k]+=p[k]; lo[2*k]-=q[k]
up[1]-=1; lo[1]+=1
res.append(("p(x^2)-x > 0 on [0,3]",positive(up,Q(0),Q(3)))); res.append(("x-q(x^2) > 0 on [1,3]",positive(lo,Q(1),Q(3))))
# zero flux: h^2 = 1 + 2(1+cos k)(1+cos k'), mean of (1+cos)^j = C(2j,j)/2^j
t0=[sum(comb(k,j)*Q(2)**j*Q(comb(2*j,j),2**j)**2 for j in range(k+1)) for k in range(7)]
# flux pattern: h acts on sparse vectors in the complex Nambu basis on Z^2 (Gaussian integers, factor 2 per application)
def app(v,sx,sy):                    # returns 2 h v ; M_x=(tz-i tx)/2, M_y=(tz-i ty)/2
    o={}
    def add(r,a,b):
        if a!=0 or b!=0:
            z=o.get(r,(0,0,0,0)); o[r]=(z[0]+a[0],z[1]+a[1],z[2]+b[0],z[3]+b[1])
    g=lambda s,z:(s*z[0],s*z[1]); pl=lambda a,b:(a[0]+b[0],a[1]+b[1]); mi=lambda a:(a[1],-a[0])     # mi: times -i
    ng=lambda a:(-a[0],-a[1])
    for (x,y),z in v.items():
        u=(z[0],z[1]); d=(z[2],z[3])
        add((x,y),g(2,u),g(-2,d))
        s=sx(x,y); add((x+1,y),g(s,pl(u,mi(d))),g(s,pl(ng(d),mi(u))))
        s=sx(x-1,y); add((x-1,y),g(s,pl(u,ng(mi(d)))),g(s,pl(ng(d),ng(mi(u)))))
        s=sy(x,y); add((x,y+1),g(s,pl(u,ng(d))),g(s,pl(u,ng(d))))
        s=sy(x,y-1); add((x,y-1),g(s,pl(u,d)),g(s,pl(ng(u),ng(d))))
    return o
fx=lambda x,y:-1 if (x%2==0 and y%4 in (0,3)) else 1; one=lambda x,y:1       # flux in plaquette (even x, y=0,2 mod 4 shifted)
nf=sum(fx(x,y)*fx(x,y+1)<0 for x in range(4) for y in range(4)); res.append(("4 fluxes in a 4x4 cell",nf==4))
t1=[Q(0)]*7
for x in range(2):
    for y in range(4):
        for c in ((1,0,0,0),(0,0,1,0)):
            v={(x,y):c}
            for k in range(7):
                t1[k]+=Q(sum(a*a for z in v.values() for a in z),4**k*16)
                if k<6: v=app(v,fx,one)
print("traces",[str(t) for t in t0],[str(t) for t in t1])
e=2*(sum(a*b for a,b in zip(q,t0))-sum(a*b for a,b in zip(p,t1))); print("e* >=",float(e)); res.append(("e* >= 4/50",e>=Q(4,50)))
# trial vector: Majorana (c,d) -> Nambu (u,v) with gamma-vector (c,d): u=(c+i d)/sqrt2, v=(c-i d)/sqrt2 ; keep sqrt2 outside
T=json.load(open(DATA+"/trial_vector.json")); vec={}
for k,r in enumerate(T["sites"]): c,d=T["vector"][2*k:2*k+2]; vec[tuple(r)]=(c,d,c,-d)
bad=0
sy=lambda x,y:0 if (x,y)==(0,0) else (-1 if (y==0 and x<0) else 1)
w=app(vec,one,sy); n2=Q(sum(a*a for z in vec.values() for a in z),2); h2=Q(sum(a*a for z in w.values() for a in z),8)
# component of M_y at the lower end: M_y^+M_y=(1-tau_x)/2, unit vector (1,-1)/sqrt2 up to phase
z=vec[(0,0)]; re=z[0]-z[2]; im=z[1]-z[3]; ov2=Q(re*re+im*im,4)
a=Q(43,100)                          # sqrt(ov2) >= a sqrt(n2) + sqrt(h2)  <=>  ov2 - a^2 n2 - h2 >= 2 a sqrt(n2 h2)
t=ov2-a*a*n2-h2; res.append(("alpha >= 0.43",t>0 and t*t>=4*a*a*n2*h2)); print("overlap",float(ov2/n2)**.5,"residual",float(h2/n2)**.5)
for s,v in res: print("ok  " if v else "FAIL",s)
print("RESULT certificates_b:","ALL OK" if all(v for s,v in res) else "FAILED")
