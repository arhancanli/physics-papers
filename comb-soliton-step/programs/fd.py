# Floating point only, a test and not a part of the proof: steady pulse and spectrum with finite differences of order 8 in real form (no Fourier series). usage: fd.py spec | specB
import numpy as np, sys
d=8/225
c8=[-205/72,8/5,-1/5,8/315,-1/560]
def D2(m,par):          # half ring, cell-centred grid x_i=(i+1/2)h, mirror (par=+1) or antimirror (-1) at 0 and pi
    h=np.pi/m; M=np.zeros((m,m)); I=np.arange(m)
    for o,c in enumerate(c8):
        for s in ((0,) if o==0 else (o,-o)):
            j=I+s; g=np.ones(m); a=j<0; j=np.where(a,-1-j,j); g[a]=par; b=j>=m; j=np.where(b,2*m-1-j,j); g[b]=g[b]*par; M[I,j]+=c*g
    return M/h**2
def Jac(A,B,z,D):
    m=len(A); n=A*A+B*B; I=np.eye(m); H1=-d*D+np.diag(z-(3*A*A+B*B)); H2=-d*D+np.diag(z-(A*A+3*B*B)); C=np.diag(-2*A*B); return np.block([[C-I,H2],[-H1,-C-I]])
def F(A,B,z,D,f): n=A*A+B*B; return np.concatenate([-d*(D@B)-n*B+z*B-A+f, d*(D@A)+n*A-z*A-B])
def seed(z,f,m):
    x=(np.arange(m)+.5)*np.pi/m; r=np.roots([1,-2*z,1+z*z,-f*f]); r=min(t.real for t in r if abs(t.imag)<1e-9); u=f/(1+1j*(z-r))+np.sqrt(2*z)*np.exp(1j*np.arccos(min(1,np.sqrt(8*z)/np.pi/f)))/np.cosh(x*np.sqrt(z/d)); return u.real,u.imag
def newton(A,B,z,D,f):
    for _ in range(30):
        s=np.linalg.solve(Jac(A,B,z,D),F(A,B,z,D,f)); m=len(A); A,B=A-s[:m],B-s[m:]
        if abs(s).max()<1e-10: return A,B
    raise SystemExit('newton')
def top(A,B,z,D,k=5): e=np.linalg.eigvals(Jac(A,B,z,D)); e=e[e.imag>=-1e-9]; return e[np.argsort(-e.real)][:k]
if sys.argv[1]=='spec':
    m=400; f=2.8; De,Do=D2(m,1),D2(m,-1); A,B=newton(*seed(6.,f,m),6.,De,f)
    def go(z0,z1,A,B,n):
        for z in np.linspace(z0,z1,n)[1:]: A,B=newton(A,B,z,De,f)
        return A,B
    a,b=go(6.,4.7855,A,B,12); g=lambda z,a,b:(lambda q:(top(*q,z,De)[0],q))(newton(a,b,z,De,f))
    za,zb=4.784,4.787; ea,_=g(za,a,b); eb,_=g(zb,a,b)
    for _ in range(4): zc=za-ea.real*(zb-za)/(eb.real-ea.real); ec,_=g(zc,a,b); za,ea,zb,eb=zb,eb,zc,ec
    e1,_=g(zc-.01,a,b); e2,_=g(zc+.01,a,b); print('FD Hopf zH=%.7f omega=%.6f slope=%.4f'%(zc,ec.imag,(e2.real-e1.real)/.02))
    for z in (5.2,7.): q=go(6.,z,A,B,9 if z<9 else 15); print('z',z,'peak^2 %.4f'%((q[0]**2+q[1]**2)[0]),'even',np.round(top(*q,z,De,3),5),'odd',np.round(top(*q,z,Do,2),6))
    print('RESULT fd spec done')
if sys.argv[1]=='specB':
    m=900; f=6.8; De,Do=D2(m,1),D2(m,-1); A,B=newton(*seed(56.,f,m),56.,De,f); I=A*A+B*B; x=(np.arange(m)+.5)*np.pi/m; i=np.where(I<I[0]/2)[0][0]; xh=x[i-1]+(I[i-1]-I[0]/2)/(I[i-1]-I[i])*(x[1]-x[0]); print('B peak^2(at h/2) %.3f fwhm %.1f fs'%(I[0],2*xh/(2*np.pi*35.2e9)*1e15),'even',np.round(top(A,B,56.,De,2),4),'odd',np.round(top(A,B,56.,Do,2),5)); print('RESULT fd specB done')
