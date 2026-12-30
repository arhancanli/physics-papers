#!/usr/bin/env python3
# Floating point: twist matrix (Birkhoff normal form of order 4) of the string crystal in the linear trap: with rf harmonics, against the closed formula in the limit q->0
import sys, numpy as np, itertools
def load(fn):
    L=open(fn).read().split("\n"); M=int(L[0]); b=[];X=[]
    for j in range(3):
        v=list(map(float,L[1+j].split())); b.append(v[0]); X.append(np.array(v[1:]))
    h={}
    for l in L[4:]:
        v=l.split()
        if v: h[int(v[0])]=np.array(list(map(float,v[1:])))
    return M,np.array(b),X,h
def quad(fn):
    M,b,X,h=load(fn); W=2*M+1; F=8*W; t=np.arange(F)*np.pi/F
    e=np.exp(2j*np.outer(np.arange(-M,M+1),t)); P=[(x[:,None]*e).sum(0) for x in X]
    z3=h[3][0]+2*sum(h[3][m]*np.cos(2*m*t) for m in range(1,M+1)); z4=h[4][0]+2*sum(h[4][m]*np.cos(2*m*t) for m in range(1,M+1))
    # polynomial as dict exponent->time samples
    def mul(A,B):
        C={}
        for a,u in A.items():
            for c,v in B.items():
                k=tuple(i+j for i,j in zip(a,c)); C[k]=C.get(k,0)+u*v
        return C
    def lin(j):
        a=[0]*6;a[2*j]=1;c=[0]*6;c[2*j+1]=1; return {tuple(a):P[j],tuple(c):P[j].conj()}
    x,y,z=lin(0),lin(1),lin(2); x2,y2,z2=mul(x,x),mul(y,y),mul(z,z)
    def add(*T):
        C={}
        for f,A in T:
            for k,v in A.items(): C[k]=C.get(k,0)+f*v
        return C
    rho=add((1,x2),(1,y2)); V3=add((-1*z3,mul(z2,z)),(1.5*z3,mul(z,rho))); V4=add((z4,mul(z2,z2)),(-3*z4,mul(z2,rho)),(3/8*z4,mul(rho,rho)))
    Q=np.zeros((3,3)); 
    def put(ex,c):
        l=[j for j in range(3) for _ in range(ex[j])]; i,j=l; Q[i,j]+=c/2; Q[j,i]+=c/2
    for k,v in V4.items():
        if k[0]==k[1] and k[2]==k[3] and k[4]==k[5]: put((k[0],k[2],k[4]),v.mean().real)
    # second order: -1/2 sum_{k,m} (k.d_I)|v_km|^2/(k.b+2m); v_km(I)=I^{|k|/2} sum_c coef I^c
    G={}; mind=9
    for k,v in V3.items():
        kk=(k[0]-k[1],k[2]-k[3],k[4]-k[5]); c=tuple(min(k[2*j],k[2*j+1]) for j in range(3)); f=np.fft.fft(v)/F
        G.setdefault(kk,{})[c]=f
    for kk,D in G.items():
        for m in range(-2*M,2*M+1):
            d=np.dot(kk,b)+2*m; mind=min(mind,abs(d))
            for c1,f1 in D.items():
                for c2,f2 in D.items():
                    w=(f1[m]*np.conj(f2[m])).real; ex=[abs(kk[j])+c1[j]+c2[j] for j in range(3)]
                    for j in range(3):
                        if kk[j] and ex[j]:
                            e2=ex[:]; e2[j]-=1; put(e2,-0.5*w*kk[j]*ex[j]/d)
    return b,2*Q,mind   # K4 = 1/2 I.T I with T=2Q
def limit(b):
    g=b[2]**2/3; n=b/np.sqrt(g); K=[4*n[i]**2/(4*n[i]**2-3) for i in (0,1)]
    S=np.zeros((3,3)); S[2,2]=.25
    for i in (0,1): S[i,i]=3*K[i]/16; S[i,2]=S[2,i]=-.75*K[i]
    D=np.diag(1/n); return 2*D@S@D
for fn in sys.argv[1:]:
    b,T,mind=quad(fn); print(fn.split("/")[-1],"beta",b,"min divisor deg3",round(mind,5)); print(" T full\n",T,"\n det",np.linalg.det(T)); L=limit(b); print(" T formula\n",L,"\n det",np.linalg.det(L))
