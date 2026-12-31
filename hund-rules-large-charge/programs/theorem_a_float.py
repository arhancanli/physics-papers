# Second program for Theorem A, floating point, shares no code with the first: hydrogenic Slater integrals (rational), Slater determinants in shell n, all terms by S+ and L+ norms
import sys, resource
from fractions import Fraction as F
from math import factorial as f, sqrt
from itertools import combinations
import numpy as np
def wigner_3j(a,b,c,x,y,z):
    if x+y+z or abs(x)>a or abs(y)>b or abs(z)>c or not abs(a-b)<=c<=a+b: return 0.
    t=sum(F((-1)**k,f(k)*f(c-b+k+x)*f(c-a+k-y)*f(a+b-c-k)*f(a-k-x)*f(b-k+y)) for k in range(a+b+c+1) if min(c-b+k+x,c-a+k-y,a+b-c-k,a-k-x,b-k+y)>=0)
    D=F(f(a+b-c)*f(a-b+c)*f(b+c-a),f(a+b+c+1))*f(a+x)*f(a-x)*f(b+y)*f(b-y)*f(c+z)*f(c-z)
    return (-1)**(a-b-z)*float(t)*sqrt(float(D))
swap=sys.argv[1] if len(sys.argv)>1 else ''
def rad(n,l): # unnormalised coefficients {power:coef} times exp(-r/n), and norm^2
    c={l+j:F((-1)**j*f(n+l),f(n-l-1-j)*f(2*l+1+j)*f(j))*F(2,n)**j for j in range(n-l)}
    nn=sum(a*b*F(f(p+q+2))/F(2,n)**(p+q+3) for p,a in c.items() for q,b in c.items())
    return c,nn
def half(a,al,b,be): # int r^a e^-al r int_0^r s^b e^-be s
    return F(f(b))/be**(b+1)*(F(f(a))/al**(a+1)-sum(be**j/f(j)*F(f(a+j))/(al+be)**(a+j+1) for j in range(b+1)))
RC={}
def R(k,a,c,b,d): # a,c at r1; b,d at r2, entries (n,l)
    key=(k,a,c,b,d)
    if key in RC: return RC[key]
    A,na=rad(*a);C,nc=rad(*c);B,nb=rad(*b);D,nd=rad(*d)
    al=F(1,a[0])+F(1,c[0]);be=F(1,b[0])+F(1,d[0]);s=F(0)
    for p,x in A.items():
        for q,y in C.items():
            for u,z in B.items():
                for v,w in D.items():
                    s+=x*y*z*w*(half(p+q+1-k,al,u+v+2+k,be)+half(u+v+1-k,be,p+q+2+k,al))
    RC[key]=float(s)/sqrt(float(na)*float(nc)*float(nb)*float(nd)); return RC[key]
CC={}
def ck(k,l,m,L,M):
    key=(k,l,m,L,M)
    if key not in CC:
        CC[key]=0. if abs(m-M)>k or (l+L+k)%2 or not abs(l-L)<=k<=l+L else (-1)**m*sqrt((2*l+1)*(2*L+1))*float(wigner_3j(l,k,L,0,0,0))*float(wigner_3j(l,k,L,-m,m-M,M))
    return CC[key]
def V(a,b,c,d):
    if a[2]+b[2]!=c[2]+d[2]: return 0.
    s=0.
    for k in range(5):
        x=ck(k,a[1],a[2],c[1],c[2])*ck(k,d[1],d[2],b[1],b[2]) if k<=min(a[1]+c[1],b[1]+d[1]) else 0.
        if x: s+=x*R(k,a[:2],c[:2],b[:2],d[:2])
    return s
def shell(n): return [(n,l,m) for l in range(n) for m in range(-l,l+1)]
def run(n,kk):
    core=[o for q in range(1,n) for o in shell(q)]; sh=shell(n); ns=len(sh)
    Ec=sum(2*V(a,b,a,b)-V(a,b,b,a) for a in core for b in core)
    e=[sum(2*V(a,b,a,b)-V(a,b,b,a) for b in core) for a in sh]
    if swap: # exchange one-body energies of two l values
        i,j=int(swap[0]),int(swap[1]); x={o[1]:e[t] for t,o in enumerate(sh)}; e=[x[{i:j,j:i}.get(o[1],o[1])] for o in sh]
    so=[(i,s) for i in range(ns) for s in (0,1)]; no=2*ns
    T={}
    for r,s in combinations(range(no),2):
        L=[]
        for p,q in combinations(range(no),2):
            (i,a),(j,b),(g,c),(h,d)=so[p],so[q],so[r],so[s]; v=0.
            if a==c and b==d: v+=V(sh[i],sh[j],sh[g],sh[h])
            if a==d and b==c: v-=V(sh[i],sh[j],sh[h],sh[g])
            if abs(v)>1e-14: L.append((p,q,v))
        T[r,s]=L
    ml=[sh[i][2] for i,_ in so]; pl=[sh[i][1] for i,_ in so]; bits=[1<<p for p in range(no)]
    pc=lambda x,p:-1 if bin(x&(bits[p]-1)).count('1')&1 else 1
    def raise_(vec,kind):
        out={}
        for d,x in vec.items():
            for p in range(no):
                if not d&bits[p]: continue
                i,s=so[p]
                if kind=='S':
                    if s==1: continue
                    q=p+1; w=1.
                else:
                    _,l,m=sh[i]
                    if m==l: continue
                    q=p+2; w=sqrt(l*(l+1)-m*(m+1))
                if d&bits[q]: continue
                y=d^bits[p]; z=y|bits[q]; out[z]=out.get(z,0.)+x*w*pc(d,p)*pc(y,q)
        return sum(x*x for x in out.values())
    for k in kk:
        B={0:[],1:[]}
        for o in combinations(range(no),k):
            if sum(p&1 for p in o)==(k+1)//2 and sum(ml[p] for p in o)==0: B[sum(pl[p] for p in o)%2].append(o)
        lev=[]
        for par,b in B.items():
            if not b: continue
            ix={sum(bits[p] for p in o):t for t,o in enumerate(b)}; H=np.zeros((len(b),)*2)
            for t,o in enumerate(b):
                D=sum(bits[p] for p in o); H[t,t]+=Ec+sum(e[so[p][0]] for p in o)
                for r,s in combinations(o,2):
                    y1=D^bits[s]; y=y1^bits[r]; sg=pc(D,s)*pc(y1,r)
                    for p,q,v in T[r,s]:
                        if y&(bits[p]|bits[q]): continue
                        z=y|bits[p]; H[ix[z|bits[q]],t]+=v*sg*pc(y,p)*pc(z,q)
            assert abs(H-H.T).max()<1e-11
            w,U=np.linalg.eigh(H); ds=list(ix)
            for j in range(min(4,len(w))):
                vec={ds[t]:U[t,j] for t in range(len(ds)) if abs(U[t,j])>1e-13}
                M=(k%2)/2; s2=raise_(vec,'S')+M*(M+1); l2=raise_(vec,'L')
                lev.append((w[j],2*(-.5+sqrt(.25+s2))+1,-.5+sqrt(.25+l2),par))
        lev.sort(); nc=len(core)*2
        print(nc+k,' '.join(f'{x[0]:.7f}:{x[1]:.3f}/{x[2]:.3f}{"+-"[x[3]]}' for x in lev[:3]),[len(B[0]),len(B[1])],flush=True)
        mb=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
        if mb>280: sys.exit('memory %d'%mb)
if not swap or swap=='01': run(2,range(1,9))
run(3,range(1,19)); print('peak MB',round(mb) if 0 else round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
