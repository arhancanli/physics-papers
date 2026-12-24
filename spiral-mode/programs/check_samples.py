"""Floating-point control: the one-sided bounds of bounds.py against raw values at sample points (floating point). python check_samples.py FOLDER_WITH_LOGS"""
import numpy as np, sys
rng=np.random.default_rng(7); B=sys.argv[1]; o0=.878886+.127205j
sup={float(l.split()[2]):float(l.split()[-1]) for l in open(B+'/S.log') if l.startswith('SUP')}
def Dn(nu,x,om): x4=x**4; H=x4/(1+x4); return H*(7*nu-12-8/(1+x4))/(nu-om*x)
for th,Sv in sorted(sup.items()):
    t=np.linspace(-8,16,24001); best=0
    for k in range(6):
        om=o0+1e-5*np.exp(2j*np.pi*rng.random())*(k>0); x=np.exp(t+1j*th); z=om*x
        for q in np.tan(np.linspace(-1.5,1.5,121)): best=max(best,np.abs(Dn(z.real+q*z.imag,x,om)).max())
    print('S theta %.2f bound %.6f largest sample %.6f %s'%(th,Sv,best,'ok' if best<=Sv else 'VIOLATED'))
# shifted weights
bad=0; mx=0
for th in (.32,.30):
    for s in (.98,.49,-.49,-.98):
        for nu in np.concatenate([rng.uniform(-60,60,150),10**rng.uniform(1,4,50)]):
            t=np.linspace(-14,18,6001); x=np.exp(t+1j*th); v=np.abs(np.exp(s*t)*Dn(nu,x,o0)).max(); aw=abs(o0); st=np.sin(th+np.angle(o0)); S0=sup[th]
            b=42/aw+(2**s*S0+14*2**(s-1))*abs(nu/aw)**s if s>0 else S0+20/(aw*st); mx=max(mx,v/b); bad+=v>b
print('weights x^s D: largest value/bound %.3f, violations %d'%(mx,bad))
# covering of the ellipse
cols=[]
for i in (1,2,3,4):
    for l in open(B+'/E%d.log'%i):
        if l.startswith('COL'): w=l.split(); d=dict(zip(w[3::2],w[4::2])); sa=1.05*(1.06+1/1.06)/2; cols.append((1.05-sa+2*sa*int(w[1])/int(w[2]),1.05-sa+2*sa*(int(w[1])+1)/int(w[2]),{k:float(v) for k,v in d.items() if k!='ok'}))
cols.sort(key=lambda c:c[0]); sa=1.05*(1.06+1/1.06)/2; sb=1.05*(1.06-1/1.06)/2; N=512; k=np.fft.fftfreq(N,1/N); ug=2*np.pi*np.arange(N)/N
fac=np.cumprod(np.concatenate([[1.],np.arange(1,40)]))
def G_y(u,a):
    w=np.cos(u); p=[np.ones_like(w),w]; s=p[0]/2+2*a*p[1]/6; pw=2*a
    for n in range(2,36): p.append(w**n+p[n-2]); pw=pw*2*a; s=s+pw*p[n]/fac[n+2]
    sh=np.sinh(2*a)/(2*a); return np.sqrt(4*s/sh),np.log(sh)/2-a*w
class Orb:
    def __init__(o,a):
        o.a=a; G,y=G_y(ug+0j,a); g1=np.exp(y)/G; g2=np.exp(-y)/G; f1=np.fft.fft(g1)/N; f2=np.fft.fft(g2)/N; o.m1=f1[0]; o.kap=1/o.m1; o.Om=f2[0]/f1[0]; K=np.arange(1,61); o.b1=2*f1[K]/K/f1[0]; o.b2=2*(f2[K]-o.Om*f1[K])/K; o.K=K
    def chi(o,u): return u+(o.b1[:,None]*np.sin(o.K[:,None]*u[None])).sum(0)
    def dl(o,u): return (o.b2[:,None]*np.sin(o.K[:,None]*u[None])).sum(0)
R={k:0. for k in ('J','yu','th','Cu','arg','log10W','minJ')}; viol=0; tested=0
for c in cols[::9]+cols[-3:]+cols[306:314]:
    for rep in range(3):
        x=rng.uniform(c[0],c[1]); im=sb*np.sqrt(max(0,1-((x-1.05)/sa)**2))*(1 if rep==0 else rng.random()); a=complex(x,im); 
        if abs(a)<1e-3: continue
        e=1e-5; o,p,q=Orb(a),Orb(a+e),Orb(a-e); u=np.linspace(0,np.pi,60)+1j*rng.choice([-1,1])*(.13 if rep<2 else rng.uniform(0,.13)); G,y=G_y(u,a); g1=np.exp(y)/G; cu=g1*o.kap
        ua=-(p.chi(u)-q.chi(u))/(2*e)/cu; ya=((G_y(u,a+e)[1]-G_y(u,a-e)[1])/(2*e))+a*np.sin(u)*ua; da=(p.dl(u)-q.dl(u))/(2*e)+(np.exp(-y)/G-o.Om*g1)*ua
        U2=lambda a:np.log(np.sinh(2*a)/(2*a))+2*a/np.tanh(2*a)-1; W=abs((U2(a+e)-U2(a-e))/(4*e)/o.kap*np.exp(-3.5*U2(a)))*np.exp(-y.real).max()*np.exp(128*im*abs(ya).max()+4*im*abs(da).max())
        v=dict(J=abs(cu).max(),yu=abs(a*np.sin(u)).max(),th=abs(np.exp(-y)/G-o.Om*g1).max(),Cu=abs(ua).max(),arg=np.degrees(max(abs(np.angle(z)) for z in (o.kap,2*o.Om-o.kap,o.kap-o.Om))),log10W=np.log10(W)); tested+=1
        for kk,vv in v.items():
            r=(vv-c[2][kk]) if kk=='log10W' else vv/c[2][kk]
            if kk=='log10W': viol+=r>0; R[kk]=max(R[kk],r) if R[kk] else r
            else: viol+=r>1; R[kk]=max(R[kk],r)
        if cu.real.min()<c[2]['minJ']: viol+=1
print('covering: %d sample points, violations %d; largest sample/bound'%(tested,viol),{k:round(float(v),3) for k,v in R.items() if k!='minJ'},'(log10W: largest difference)')
# rigid part and other numbers of the text
w=np.linspace(0,6,60001); g=w**6*np.exp(-3.5*w*w); 
for r in (.54,1,1.5,2.2756,3): H=(r*w)**4/(1+(r*w)**4); print('active fraction at R=%.2f: %.3f'%(r,(g*H).sum()/g.sum()),end='; ')
print('\nQ %.5f; factor per turn %.3f; corotation %.4f; unit of time %.2f Myr, turn %.1f, e-fold %.1f'%(np.sqrt(2/7)*2*np.pi/3.3583,np.exp(.1272045*2*np.pi/.439443),1/.439443,2*977.79/220,2*np.pi/.439443*2*977.79/220,2*977.79/220/.1272045))
