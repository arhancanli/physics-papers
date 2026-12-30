#!/usr/bin/env python3
# CONTROL (floating point): |dJ/dt| with the exact Coulomb force at random points of H2=E, against the proved bound R(E) of nfball for the same trap (point box).
# usage: test_rate.py FLOQUETFILE JFILE ax ay az q n NFBALL_IN  (n = degree of JFILE)
import sys, os, re, subprocess, numpy as np
if os.path.exists(os.environ.get("STOPFILE") or "/nonexistent/stop"): sys.exit("REFUSED: stop file")
ff,jf=sys.argv[1:3]; ax,ay,az,q=map(float,sys.argv[3:7]); n=int(sys.argv[7]); inp=sys.argv[8]
L=open(ff).read().split("\n"); M=int(L[0]); b=[];X=[]
for j in range(3): v=list(map(float,L[1+j].split())); b.append(v[0]); X.append(np.array(v[1:]))
b=np.array(b); ms=np.arange(-M,M+1); rng=np.random.default_rng(3)
A=np.loadtxt(jf); dg=A[:,0].astype(int); ex=A[:,1:7].astype(int); m=A[:,7]; co=A[:,8]   # all coefficients: small ones left out would show as a change of J
kb=(ex[:,0]-ex[:,1])*b[0]+(ex[:,2]-ex[:,3])*b[1]+(ex[:,4]-ex[:,5])*b[2]
rs=(.03,.05,.08); Es=[1.5*az*r*r for r in rs]
out=subprocess.run([os.path.join(os.environ["BINDIR"],"nfball"),inp,str(n),"5"]+[repr(e) for e in Es],capture_output=True,text=True).stdout
R=[float(x) for x in re.findall(r"dJ/dt\| <= (\S+) ",out)]; KP=[float(x) for x in re.findall(r"\|J-H2\| <= ([^*]+)\*E",out)]
for r,E,B,K in zip(rs,Es,R,KP):
    worst=wj=0
    for _ in range(600):
        t=rng.uniform(0,np.pi); w=rng.normal(size=6).view(complex); w*=np.sqrt(E/np.sum(b*abs(w)**2)); P=np.array([(x*np.exp(2j*ms*t)).sum() for x in X]); u=2*(P*w).real
        x,y,z=u; rr=np.sqrt(x*x+y*y+(1+z)**2); s=(2*z+u@u); # exact nonlinear part of the force: a_z (r/|r|^3 - e_z - linear part)
        g=np.expm1(-1.5*np.log1p(s)); F=az*np.array([x*g,y*g,(1+z)*g+z+2*z]) # g=|r|^-3-1; the linear part of r/|r|^3-e_z is (x,y,-2z)
        v=np.empty(6,complex); v[0::2]=w; v[1::2]=w.conj(); T=np.exp(2j*m*t)*co; pw=[[v[i]**k for k in range(n+1)] for i in range(6)]; pw=np.array(pw)
        f=[pw[i][ex[:,i]] for i in range(6)]; mono=T*np.prod(f,axis=0); d=(1j*(2*m+kb)*mono).sum()
        for j in range(3):
            de=(ex[:,2*j]*mono).sum()/v[2*j]+b[j]*v[2*j+1]; db=(ex[:,2*j+1]*mono).sum()/v[2*j+1]+b[j]*v[2*j]
            d+=(de*(-1j*P[j].conj())+db*(1j*P[j]))*F[j]
        worst=max(worst,abs(d)); wj=max(wj,abs(mono.sum()))
    print("size %.2f: largest sampled |dJ/dt|/E %.2e, proved %.2e, ratio %.1e | largest |J-H2|/E %.4f, proved %.4f"%(r,worst/E,B/E,worst/B,wj/E,K),"OK" if worst<=B and wj<=K*E else "VIOLATED")
