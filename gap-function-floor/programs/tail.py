# Tail lemma: cost of replacing x by its first N entries, with x_n <= x_0/(n+1), x_0=1. epsB: W>=0.1, units 2W^2/(1+W^2); epsS: W<=0.1, units 2W^2.
import sys,numpy as np
from functools import lru_cache
h=.1; h1=.03; BS=(.97,.9,.8,.65,.5); MM=6000
CPH=np.array([0,.7025,.34,.13125,.025,.005]); EY=.61875
Phi=lambda v,W:2*W*abs(v)*np.arctan(abs(v)/W)-W*W*np.log1p(v*v/(W*W))
def w1cells(D):           # W_1 distance of the laws of w^2 under nu_n and under the uniform law on [n,n+1], n=1,2,3; monotone bracketing of the two CDFs
    F0=lambda x:np.arcsinh(x/D); F1=lambda x:np.sqrt(x*x+D*D); out=[.82]
    for n in (1,2,3):
        best=0
        for b in (BS if n==1 else (0,)):
            u=[(b,1+h1)] if n==1 else [(n-h,n+h)]; lo,hi=u[0]; x=np.linspace(lo,n+1+h,20001); cl=lambda a,c:np.clip(x,a,c)
            I=lambda a,c,al,be:al*(F0(cl(a,c))-F0(a))+be*(F1(cl(a,c))-F1(a)); t=hi-lo
            C=I(lo,hi,-lo/t,1/t)+I(hi,n+1-h,1,0)+I(n+1-h,n+1+h,(n+1+h)/(2*h),-1/(2*h)); C/=C[-1]; U=np.clip(x-n,0,1); d=np.maximum(C[1:]-U[:-1],U[1:]-C[:-1]); best=max(best,(d*np.diff(x*x)).sum())
        out.append(best*1.001)
    return out
@lru_cache(None)
def pre(N,D):
    x=1/(np.arange(MM+1)+1.); q={}; X=np.cumsum(x); J=MM//2; r=np.zeros(J); Sm=np.zeros(J); rp=np.zeros(J); m=np.arange(MM+1)
    for j in range(J):
        a=max(N,j); r[j]=(1 if j==0 else 2)*((x[a:]*x[a-j:MM+1-j]).sum()+1.1/(MM-j))      # m>=N, n=m-j ; remainder of the sum over m>MM
        if j>0:
            n=np.arange(max(0,N-j),N); Sm[j]=4*(x[n]*x[n+j]).sum(); i=np.arange(0,j); k=j-1-i; M=np.maximum(i,k)>=N; lo=np.minimum(i,k)[M]
            full=(x[i[M]]+x[k[M]])**2; hat=np.where(lo<N,x[lo]**2,0); Sm[j]+=(full-hat).sum(); rp[j]=(x[i[M]]*x[k[M]]).sum()
    s=np.zeros(MM+1); s[4:]=(1/12+h*h/3)*D*D/(m[4:]-h)**3*np.sqrt(1+D*D/(m[4:]-h)**2)
    A5=np.zeros(J); P5=np.zeros(J)
    for j in range(J): a=max(N,j+4); A5[j]=(.5 if j==0 else 1.)*((x[a:]*x[a-j:MM+1-j]*(s[a:]+s[a-j:MM+1-j])).sum()+1e-9)
    for n in range(4,400):
        mm=np.arange(max(N,n) if n>=N else N,min(MM,J-n-1)); c=x[n]*x[mm]*(s[n]+s[mm])*(1. if n<N else 1.); c=np.where((n>=N)&(mm==n),.5*c,c); np.add.at(P5,n+mm,c)
    neg=np.zeros(J); j=np.arange(1,J); neg[1:]=np.where(j<N,x[N]*x[np.maximum(N-j,0)],2*x[j])
    q.update(x=x,r=r,Sm=Sm,rp=rp,s=s,A5=A5,P5=P5,neg=neg,w1=w1cells(D),J=J); return q
def terms(W1,W2,N,D):
    q=pre(N,D); x=q['x']; J=q['J']; j=np.arange(J); W=np.sqrt(W1*W2); dt=np.log(W2/W1)/2; f=np.exp(4*dt); sc=2*W*W/(1+W*W)*np.exp(-2*dt); e=[0]*8; m=np.arange(N,MM+1.); xm=x[N:]
    l1=lambda v:np.where(v<=1.1*W/np.sqrt(3)*np.exp(dt),1.2991/W,4*W*W*np.maximum(v,1e-9)/(W*W+v*v)**2); l2=lambda v:12*W*W/(W*W+np.maximum(v,0)**2)**2
    c=4*W*W*np.maximum(W2**2-3*(j[1:]-1.)**2,0)/(W*W+(j[1:]-1.)**2)**3/12
    if 2*W2*W2*(1/(1+W1*W1)-(Phi(2.,W2)-2*Phi(1.,W2))/(2*W2*W2))<0: c[0]=0.        # delta(1)<=0 on [W1,W2]: G(1) at W1, the integral at W2
    e[1]=.25*(c*q['Sm'][1:]).sum()*f; e[2]=.25*(l2(j[N+1:]-1.)/12*2*(1/N-1/j[N+1:])).sum()*f
    if W2/np.sqrt(3)+2>J: e[1]+=.02/W1      # part of the sum beyond the table
    if W2>500: e[2]+=.04/W1
    e[3]=(xm**2*D*D/(m-h)**2*np.minimum(2*(m+.5),np.pi*W2)).sum()+2*D*D/(2*MM**2)*2
    A=(h*h/3)*(2*W*W/(W*W+(j[1:]-.2)**2)*q['neg'][1:]).sum()*f if W2<=3 else 9.; ind=j-1.2<W2/np.sqrt(3); B=.5*h*h/3*4/W**2*((q['r']+q['rp'])[ind].sum())*f; e[4]=min(A,B)
    e[5]=((q['A5']*(l1(np.maximum(j-1.2,0))+0)).sum()+(q['P5']*l1(np.maximum(j-.2,0))).sum())*f
    for n in range(4):
        v=m-n-1.1; e[6]+=x[n]*(xm*(q['s'][N:]*(l1(v-h)+l1(m-h))+h*h/3*(l2(v-h)+l2(m-h))+.5*q['w1'][n]*(l2(v)+l2(m)))).sum()*f
    be=(CPH*2*W*W/(W*W+np.arange(6.)**2)).sum()/EY*np.exp(2*dt); e[7]=be*((xm**2*(m+.5)*D*D/(m-h)**2).sum()+D*D/(2*MM**2)*1.1)
    return [t/sc for t in e[1:]]
def epsB(W1,W2,N,D): return sum(terms(W1,W2,N,D))*1.01+1e-6
def epsS(N,D):            # all W in (0,0.1], units 2W^2; items s1..s7 of the text
    q=pre(N,D); x=q['x']; j=np.arange(1,q['J']); m=np.arange(N,MM+1.); xm=x[N:]; Y2=1/N**2; th=D*D/(2*(N-1-h)**2); et=D*D/(N-h)**2; be=1.2992
    s=[h*h/3*(q['neg'][1:]/(j-.2)**2).sum(), .5*((1/N-1/j[N:])*.5/(j[N:]-1.)**4).sum(), 1.02*h/3*x[N]**2/(N-h), et*Y2+2*8*th*Y2*1.1+8*th*Y2+et*Y2+.5*(xm**2*(D/(m-h)**2+et/(m-h))).sum()]
    ep=lambda n:1.01*D*D/2*(1/(n-h)**2-1/(n+1+h)**2); s.append(sum(x[n]*(ep(n)+ep(N))*(xm*np.minimum(4.,1/np.maximum(m-n-1.2,.01)**2+1/(m+n-.2)**2)).sum() for n in range(4,N)))
    l2=lambda v:6/v**4; s.append(sum(x[n]*(xm*(ep(N)*2/(m-n-1.2)**2+h*h/3*(l2(m-n-1.2)+l2(m-h))+.5*q['w1'][n]*(l2(m-n-1.1)+l2(m)))).sum() for n in range(4))); s.append(be*((xm**2*(m+.5)*D*D/(m-h)**2).sum()+1e-8)); return s
if __name__=='__main__':
    D=float(sys.argv[1]); N=int(sys.argv[2]); print('w1',np.round(pre(N,D)['w1'],4)); s=epsS(N,D); print('small W: items',' '.join('%.2e'%z for z in s),'sum %.5f'%sum(s),'loc loss factor %.4f times min(x_{N-1}^2, 2/(N(N+1)))'%(1.2992*h/3*(N+.01)*1.001))
    w=.01; A=np.arctan; sp=(.5*np.log(.65/.05)-2*h/3*10*(A(8)-A(2)))+.5*np.log(1.01/.65)+(20*(A(20)-A(10))-.5*np.log(4.01/1.01))-1-2*h/3/.8; print('surplus at distance one (positive terms at W=0.1, negative terms at W=0): %.3f (must be > 0)'%sp); assert sp>0
    for W in (.1,.15,.2,.3,.5,1,1.5,2,3,5,8,12,20,40,100,400,1500,1e4): t=terms(W,W*1.02,N,D); print('W %g'%W,' '.join('%.5f'%z for z in t),'sum %.5f'%sum(t))
