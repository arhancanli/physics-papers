# Second order: the graph with three lines ("sunset") and its second derivatives, d = 3 (test) and d = 1 (control).
# usage: sunset.py compare | test [CSV] | control [CSV]
import numpy as np, sys
def freqs(T,W=3.2): n=int(W/(2*np.pi*T))+1; return np.pi*T*(2*np.arange(-n,n)+1)
def position(T,kap,ks,dr,dp,d=3):      # Fourier transform of C(t,x)^2 C(-t,-x)
    w=freqs(T); Nt=4*len(w); t=(np.arange(Nt)+.5)/(Nt*T); p=(np.arange(int(2.05/dp))+.5)*dp; e=p*p-1; r=(np.arange(int(14/T/dr))+.5)*dr
    g=np.exp(-w[:,None]**2-e**2)/(1j*w[:,None]-e); ft=T*np.exp(-1j*np.outer(t,w))@g; fm=T*np.exp(1j*np.outer(t,w))@g
    out=np.zeros((len(ks),len(kap)),complex); ph=np.exp(1j*np.outer(ks,t))/(Nt*T)
    for a in range(0,len(r),400):
        x=r[a:a+400]
        S=np.sin(np.outer(p,x))*p[:,None]/x*dp/(2*np.pi**2) if d==3 else np.cos(np.outer(p,x))*dp/np.pi
        s=(ph@((ft@S)**2*(fm@S)))*(4*np.pi*x**2 if d==3 else 2.)*dr
        out+=s@(np.sinc(np.outer(x,kap)/np.pi) if d==3 else np.cos(np.outer(x,kap)))
    return out
def momentum(T,kap,ks,P=2.1,N=260):    # second method, d = 3: two radial convolutions and sums over frequencies
    w=freqs(T); n=len(w); h=P/N; p=(np.arange(N)+.5)*h; C=lambda k0:np.exp(-k0**2-(p*p-1)**2)/(1j*k0-(p*p-1))
    def conv(a,b,q):
        G=np.concatenate([[0],np.cumsum((np.arange(len(b))+.5)*h*b*h)]); xs=np.arange(len(b)+1)*h; Gi=lambda x: np.interp(x,xs,G.real)+1j*np.interp(x,xs,G.imag)
        return np.array([(p*a*(Gi(np.minimum(x+p,xs[-1]))-Gi(np.abs(x-p)))).sum()*h/(4*np.pi**2*x) for x in q])
    CC=[C(x) for x in w]; Q=(np.arange(2*N)+.5)*h; out=np.zeros((len(ks),len(kap)),complex)
    for m in range(2*n-1):
        B=T*sum((1 if 2*i==m else 2)*conv(CC[i],CC[m-i],Q) for i in range(max(0,m-n+1),m//2+1))
        for a,k0 in enumerate(ks): out[a]+=T*conv(C(2*w[0]+2*np.pi*T*m-k0),B,kap)
    return out
def scan(d,Ts,csv):
    h=0.02; kap=np.arange(0.05,1.9,h); rows=[]
    for T in Ts:
        ks=np.pi*T*np.array([-1,1,3,5,7,9]); S=position(T,kap,ks,0.2 if T<.03 else .1,min(.01,.24*T),d)
        kk=abs(S[:,2:]-2*S[:,1:-1]+S[:,:-2]).max()/h**2; tt=abs(S[2:]-2*S[1:-1]+S[:-2]).max()/(2*np.pi*T)**2; dk=(S[:,2:]-S[:,:-2])/(2*h); tk=abs(dk[1:]-dk[:-1]).max()/(2*np.pi*T)
        rows.append((T,kk,tk,tt)); print("d = %d  T = %.4f  |log T| = %.2f  largest second derivative: space %.3e  mixed %.3e  time %.3e"%(d,T,-np.log(T),kk,tk,tt),flush=True)
    if csv:
        with open(csv,"w") as f: f.writelines("%d,%.6f,%.8e,%.8e,%.8e\n"%((d,)+r) for r in rows)
    return [r[3] for r in rows]
if __name__=="__main__":
    m=sys.argv[1]; csv=sys.argv[2] if len(sys.argv)>2 else None; Ts=(.2,.1,.05,.025,.0125)
    if m=="compare":
        kap=np.array([.4,1.,1.6]); ks=np.pi*.15*np.array([1,3]); A=position(.15,kap,ks,.05,.004); B=momentum(.15,kap,ks); q=abs(A-B).max()/abs(A).max(); print("T = 0.15, two methods, largest relative difference %.1e"%q); print("RESULT OK" if q<1e-4 else "RESULT NOT OK")
    elif m=="test":
        v=scan(3,Ts,csv); g=[float(b/a) for a,b in zip(v,v[1:])]; print("growth of the largest one per halving of T:",[round(x,3) for x in g]); print("RESULT OK: the growth goes to one" if g[-1]<1.1 and all(b<a for a,b in zip(g,g[1:])) else "RESULT NOT OK")
    else:
        v=scan(1,Ts,csv); g=[float(b/a) for a,b in zip(v,v[1:])]; print("growth of the largest one per halving of T:",[round(x,3) for x in g]); print("RESULT VIOLATION: in one dimension the second derivative grows like 1/T" if g[-1]>1.8 else "RESULT NONE")
