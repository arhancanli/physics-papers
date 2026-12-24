"""Final inequalities again, ball arithmetic, from the WORSE of the two programs' printed bounds (rounded up). beta: own optimisation of the two cut-off lengths."""
from flint import arb,ctx
import math
ctx.prec=200;A=lambda s:arb(s);pi=arb.pi();Re=A(170);Lx,Lz=2*pi,8*pi/7
def f6(h1,h2):   # |v|_6^2 <= f6 |v|^2 (averages): Sobolev constant 4/(3 (2 pi^2)^(2/3)), product of two tents, mean over translations
    a,b=Lx+2*h1/3,Lz+2*h2/3;return 4/(3*(2*pi**2)**(A(2)/3))*(a*b+(2*b/h1+2*a/h2)*4/pi**2)/(Lx*Lz)**(A(1)/3)
g=[(float(((2/pi).sqrt()*f6(A(i)/20,A(j)/20)**(A(3)/4)).mid()),i,j) for i in range(4,100) for j in range(4,100)];b=min(g);beta=(2/pi).sqrt()*f6(A(b[1])/20,A(b[2])/20)**(A(3)/4);be2=(2/pi).sqrt()*f6(A(3)/2,A(5)/4)**(A(3)/4)
be=be2;up=lambda x:x.str(8);print('beta optimal',up(beta),'at',b[1]/20,b[2]/20,'; with the lengths of program 2',up(be))
k=A('0.008');w=A('5.625e-6');F=A('5.1652e-8');th=A(2869);m0=A('7.791502565382');Ga=A('0.0087146696');R0,Rp0=A('9.212e-5'),A('1.347e-4');n1=A('1.000002')
t=2*k-4/pi*Re*w;N0=th*Ga-m0;B=th/N0*(n1+R0/t)/m0;M=(1/t+B*n1)/(1-B*Rp0);q=4*M*M*Re*be*F;r=2*M*F/(1+(1-q).sqrt());print('existence: t',up(t),'N0',up(N0),'M',up(M),'q',up(q),'r',up(r),'contraction factor',up(1-(1-q).sqrt()),'uniqueness radius',up(1/(2*M*Re*be)))
r=A('5.31e-6');p=4/pi*Re*w+2*Re*be*r;t=2*k-p;print('flow: p',up(p),'t',up(t),'; largest r with t>0',up((2*k-4/pi*Re*w)/(2*Re*be)));c=4/pi*Re*r
D=dict(SSS=([-m0],[th],[Ga],[R0],[Rp0],[A('0.4759')],[A('0.6466')],A('2.21316')),
 ASA=([A(0),A('1.547421775894')],[A(11826),A(13501)],[A('0.00211395357'),A('0.00185168354')],[A('1.027e-4'),A('1.008e-4')],[A('9.816e-5'),A('1.093e-4')],[A('0.5615'),A('0.5481')],[A('0.8351'),A('0.8057')],A('1.90993')),
 SAA=([A(0),A('2.366033737493')],[A(16782),A(12044)],[A('0.00148967430'),A('0.00207566727')],[A('2.066e-4'),A('2.025e-4')],[A('1.441e-4'),A('1.232e-4')],[A('0.5757'),A('0.5324')],[A('0.8056'),A('0.7163')],A('2.60819')))
for c_,(mu,tt,G,R,Rp,sf,sg,f) in D.items():
    R=[a+c*s for a,s in zip(R,sf)];Rp=[a+c*s for a,s in zip(Rp,sg)];den=min((g_+(m_-1)/t_ for g_,m_,t_ in zip(G,mu,tt)),key=lambda v:float(v.mid()))-A('1e-13');P=sum((A('2e-10')+r*f+x*y/t)**2 for x in R for y in Rp).sqrt();E=P/den
    print('RESULT const',c_,'den',up(den),'E',up(E),'growth-rate radius',up(E/Re),'needed below',min(abs(float((m_-1).mid())) for m_ in mu),'OK' if all(bool(E<abs(m_-1)) for m_ in mu) else 'FAIL','parts r|f| %.2e, |R||R\'|/t %.2e'%(float((r*f).mid()),float((R[0]*Rp[0]/t).mid())))
print('threshold -1/170 =',up(-1/Re),' growth rate',up(m0/Re));s=[.7054,.05,6.4988,-11.1464,5.2559];print('sup s, 4e5 points: %.5f'%max(sum(a*(i/4e5)**(2*j) for j,a in enumerate(s)) for i in range(400001)))
# margins of the strain bound: needed q S/(1-2q) [program 1], used 3.0/c q 1.001+1e-8 ; program 2: q'S/(1-q')
q1=3*(1-math.cos(math.pi/30))/2;c1=math.cos(math.pi/30)**3;print('strain, program 1: needed %.6f, used %.6f ; program 2: %.6f'%(3*q1/(1-2*q1),3/c1*q1*1.001+1e-8,3.4*(3*(2*math.pi/36)**2/8)/(1-3*(2*math.pi/36)**2/8)))
