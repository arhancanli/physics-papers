# Set two: the numbers of constants_one.py again, written separately from the text of the paper: double precision with explicit allowances,
# lattice integrals on a graded mesh, the constant m from the square root itself, all exponentials handled through their logarithms.
import math, os, sys
import numpy as np
P=math.pi; TOL=1e-7; b=.0918; fails=[]
def log_sum(*x):
    x=[v for v in x if v>-1e300]; m=max(x); return m+math.log(sum(math.exp(v-m) for v in x))
def check(c,t):
    if not c: fails.append(t); print('FAILS',t)
def watson(n):
    # W <= (1/pi^2) int_[0,pi]^2 1/sqrt(s(s+4)), upper sum on the mesh pi (i/n)^2; at the origin the function is <= pi/(4|p|)
    x=P*(np.arange(n+1)/n)**2; w=np.diff(x); s1=2-2*np.cos(x[:-1]); tot=0.0
    for i in range(0,n,50):
        s=s1[i:i+50,None]+s1[None,:]
        if i==0: s[0,0]=1
        v=1/np.sqrt(s*(s+4))
        if i==0: v[0,0]=0
        tot+=float(w[i:i+50]@(v@w))
    return (tot+(P/4)*(P/2)*math.sqrt(2)*w[0])/P**2*(1+1e-9)
def half_shell(d,n):
    # I_d+ on a graded mesh, value at the corner nearest to the origin
    g=1.5; x=P*(np.arange(n+1)/n)**g; w=np.diff(x); e1=4*np.sin(x[:-1]/2)**2; tot=0.0
    def f(e): return np.where(e<2*d,(1-e/(2*d)),0.0)/np.sqrt(np.where(e>0,e,1.0))
    if d==2:
        for i in range(0,n,50):
            v=f(e1[i:i+50,None]+e1[None,:])
            if i==0: v[0,0]=0
            tot+=float(w[i:i+50]@(v@w))
        tot+=(P/2)*(P/2)*math.sqrt(2)*w[0]
    else:
        for i in range(n):
            v=f(e1[i]+e1[:,None]+e1[None,:])
            if i==0: v[0,0]=0
            tot+=w[i]*float(w@(v@w))
        tot+=(P/2)*(P/2)*1.5*w[0]**2
    return tot/P**d*(1+1e-9)
def m_slab(L,l,sig=0.0):
    # tr M^2/K = sum(2M - lambda h) with M = K - sqrt(K^2 - lambda h K) = lambda h K/(K + sqrt(...)); order of the sums reversed
    lam=2-2*math.cos(2*P/L); k=np.arange(L); y=2-2*np.cos(2*P*k/L); z=2-2*np.cos(P*np.arange(l)/l); tr=0.0; n1=np.minimum(k,L-k)
    for i in range(0,L//2+1):
        mult=1 if i in (0,L//2) else 2
        e=y[i]+y[:L//2+1,None]+z[None,:]; c=np.where((np.arange(L//2+1)==0)|(np.arange(L//2+1)==L//2),1,2)[:,None]
        K=np.maximum(e,lam); a=lam*(1-b*e); root=np.sqrt(np.maximum(K*K-a*K,0)); M=a*K/(K+root); tr+=mult*float(np.sum(c*M*M/K))
    n=l*L*L; q2=1/(1+(1-sig)*lam*b); q=math.sqrt(q2)
    return (1-sig)*q2*(2-12*b)-(1+q)*tr/(q*b*lam*lam*n)-2*(1-q2)/n-4*(1-sig)*q2*b*(1-q)/(l*(1+q))-2*TOL
def m_uniform(L,sig,W):
    l=.399*L; n=l*L*L; lam=4*math.sin(P/L)**2; H=math.log(L)+.5772156650
    x=np.arange(-45,46); r=(x[45:,None,None]**2+x[None,:,None]**2+x[None,None,:]**2).ravel().astype(float); r=.99*r[(r>0)&(r<=45*45)]
    u=np.minimum(1,1/r); S=float(np.sum((4/(1+np.sqrt(1-u))**2-1)/r))+.75*2*P/43
    avg=W+H/(P*L)+(1.01*H/(2*P)+1/12)/(2*l)+1/(12*L)+.01/L
    total=avg-2*b+2*b/n+6*b*b+(S+4)/(lam*n)+2.01*lam; q2=1/(1+lam*b); q=math.sqrt(q2)
    return (1-sig)*q2*(2-12*b)-(1+q)/(4*q*b)*total-2*(1-q2)/n-4*q2*b*(1-q)/(l*(1+q))-TOL
def rate(d,L,l0,l1,m,window,logN,p):
    # window = energy above E divided by L^(d-2); every operation of the paper's Section 6-8 in logarithms
    al,be,rho,al2,be2,k1,k2,r0=p; X=L**(d-1); n0=l0*X; barrier=math.sin(P/L)**2*n0/L**(d-2)
    kap=k1*X; comm=37*d*kap*kap/n0/L**(d-2); s=m-al-(window+comm)/barrier; check(s>TOL*1e-1 and 2*kap*al>1 and 4*kap/n0<.01,'slab L=%g'%L)
    lnB=math.log(l1*X+1); gap=be-rho*rho-2/n0; slab=log_sum(math.log(al/s)-2*kap*(al-be),lnB-gap*gap*n0/8)
    fac=1+1/(l0-1)**2; Q=8*l1/(3*L)*fac*L**(2-d)                                 # bound of <v,D^-1 v>
    kap2=k2*X; v2=8/n0*fac; comm2=1.001*d*kap2**2*v2; smear=math.sqrt(v2*d/Q)
    s2=1-Q*(window*L**(d-2)+smear)/al2**2-64/3*fac*1.001*d*k2*k2/al2**2; check(s2>TOL and kap2*2/n0<.02 and be2>al2,'pair L=%g'%L)
    step=(2*rho-4*r0)*math.cos(P/32)-be2; check(step>0 and gap>0 and 16*r0<rho,'margins L=%g'%L)
    pair=math.log(32)+log_sum(math.log(2/s2)-2*kap2*(be2-al2),math.log(2)+2*lnB-step*step*n0/4)
    kern=4*lnB-r0*r0*n0/8+r0
    return math.log(d)+logN+(d-1)*math.log(L)+log_sum(math.log(2)+kern,.5*(math.log(2)+log_sum(math.log(4)+slab,math.log(3)+pair)))
def winding(L,l0,l1,m,lev,lognu,p,c):
    # Section 9, d=3
    al,be,k,rs=p; X=L*L; n0=l0*X; G=math.sin(P/L)**2*l0*L; s=m-al-111*k*k*L/l0/G; gap=be-rs*rs-2/n0; check(s>0 and gap>0,'twist slab')
    lnB=math.log(l1*X+1); tot=math.exp(lognu+log_sum(math.log(al/s)-2*k*X*(al-be),lnB-gap*gap*n0/8)); R2=rs*rs; f=(1+1/(l0-1)**2)/c**4
    for i in range(lev+1):
        a=120+8*(lev-i); s=.5-.0005-.5005*(f-1)-math.sqrt(128*f)/a-1e-9; d=2.4*math.sqrt(a)/L/math.cos(P/8); r=math.sqrt(R2)
        tot+=56*2**(lev-i)*(2/s*math.exp(-a/8)+2*math.exp(max(-700,2**(i+1)*lnB-.04*a*l0*2**i*c*c))); check(3*d<2*(r-d) and (i<lev or 3*d<r),'level %d'%i); R2-=d*d/4
    check(R2>0,'modulus'); return tot,R2
W=watson(6000); I2=half_shell(2,7000); I3=half_shell(3,420)
print('W_3 <= %.6f   I_2+ <= %.6f s_0 >= %.6f   I_3+ <= %.6f s_0 >= %.6f'%(W,I2,.5-2*I2,I3,.5-math.sqrt(6)*I3))
u0,u1=m_uniform(1000,0,W),m_uniform(1000,.01,W); print('L>=1000: m >= %.5f, with phases >= %.5f'%(u0,u1)); check(u0>.215 and u1>.205,'m for all L')
for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'parameters.txt')):
    t=line.split()
    if t[0]=='THEOREM':
        for L in (1000,2000,10000):
            for lnN in (L/20,L*L/2e4):
                r=rate(3,L,.399*L,.5*L,.215,.2828,lnN,[float(v) for v in t[1:9]]); print('THEOREM L=%d ln N=%g: ln r <= %.2f, ln r / L^2 = %.4e'%(L,lnN,r,r/L/L)); check(r<-L*L/1e4,'theorem')
    if t[0]=='TWIST':
        for L in (1000,2000,10000):
            tot,R2=winding(L,.399*L,.5*L,.205,int((L/20-math.log(1.6*L))/math.log(2))+1,L/20-math.log(.399*L),[float(v) for v in t[1:5]],.9999); print('TWIST L=%d: P(w != k) <= %.3e modulus^2 >= %.4f'%(L,tot,R2)); check(tot<4e-4,'twist')
    if t[0]=='ROW':
        L,N=int(t[1]),int(t[2]); nu=4; seq=sorted(q*2**j for q in (4,5,6,7) for j in range(40)); nu=next(v for v in seq if N/v<=L/2); lev=0
        while nu%2**(lev+1)==0 and nu//2**(lev+1)>=4: lev+=1
        ls=sorted({(j+1)*N//nu-j*N//nu for j in range(nu)}); m=min(m_slab(L,l) for l in ls); r=rate(3,L,ls[0],ls[-1],m,9*P*L/N*(1+1e-10),math.log(N),[float(v) for v in t[3:11]])
        be=P*ls[-1]/N; mt=min(m_slab(L,l,be/math.sqrt(3)) for l in ls); tot,R2=winding(L,ls[0],ls[-1],mt,lev,math.log(nu),[float(v) for v in t[11:15]],1-be*be/6); check(tot<.01,'row twist')
        print('ROW L=%d N=%d nu=%d l=%s m=%.4f log10r=%.3f log10life=%.3f twist=%.2e'%(L,N,nu,','.join(map(str,ls)),m,r/math.log(10),-r/math.log(10)-math.log10(400),tot),flush=True)
    if t[0]=='PLANE':
        C,L=int(t[1]),float(t[2]); r=rate(2,L,.399*L,.5*L,2*(.5-2*I2)-1e-5,9*P/C*(1+1e-10),math.log(C*L),[float(v) for v in t[3:11]]); print('PLANE N/L=%d L=%.1e log10 r = %.2f'%(C,L,r/math.log(10)))
print('RESULT PASS' if not fails else 'RESULT FAIL %s'%fails); sys.exit(1 if fails else 0)
