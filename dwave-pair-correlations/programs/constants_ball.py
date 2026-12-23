"""All constants of Theorem 1.2 (Section 7) in ball arithmetic (python-flint / Arb, 160 bits), with the monotonicity in lambda that gives every lambda <= 10^-80.
Written from the text by an AI system that had no part in the paper, during a critical reading; it shares no code with lambda0_a.py and lambda0_b.py.
Input: Table 1 (printed values +- half a digit, g as a lower bound; certified by plaquette_ball.py and plaquette_integer.py) and Proposition 5.3 for the list of boxes
boxes_a_all.json (ratio >= 0.0903; certified by cert_a_all.py and, for the same list, by cert_b_list_a.py).
Every line "ok" is an inequality between balls, that is, proved up to the correctness of Arb.
  python constants_ball.py [N=<number>] [tau=<number>] [no-box] [list-b]
N, tau, no-box are altered inputs for the controls and must be refused.  list-b: the same with the boxes and multipliers of program B (boxes_b_all.json)."""
import json, os, sys
from fractions import Fraction
ARG=dict(a.split("=") if "=" in a else (a,"1") for a in sys.argv[1:]); HERE=os.path.dirname(os.path.abspath(__file__))
from flint import arb, acb, ctx
ctx.prec=160
Q=lambda s: arb(s)
def iv(a,b): return arb(a).union(arb(b))
def up(x): return x.mid()+x.rad()
def lo(x): return x.mid()-x.rad()
def l10(x): return float((up(x).log()/arb(10).log()).mid())
P10=lambda e: (arb(10).log()*arb(e)).exp()
pi=arb.pi(); rows=[]; allok=True
def chk(name,a,b):
    global allok
    ok=bool(a<b) or bool(a<=b); allok&=ok; rows.append((l10(b)-l10(a),name,ok)); 
    print(f"  {'ok ' if ok else 'BAD'} {name}: {l10(a):.4f} <= {l10(b):.4f}  (log10; room {l10(b)-l10(a):.4f})")
# ------------------------------------------------------------------ 1. reduction
print("1. REDUCTION (units lambda^4, lambda^2)")
T=[l.split() for l in """0.5 0.00299 2.3038 0.4978 83.3026 82.8012 1.00366
1 0.00898 1.2863 0.4922 27.7304 27.2248 1.00477
1.5 0.01474 0.9319 0.4845 16.7410 16.2292 1.00409
2 0.01853 0.7438 0.4758 13.0802 12.5606 1.00242
2.5 0.01966 0.6235 0.4667 11.9969 11.4684 1.00049
3 0.01812 0.5384 0.4577 12.5634 12.0251 0.99889
3.5 0.01424 0.4744 0.4491 15.3208 14.7723 0.99805
4 0.00847 0.4242 0.4410 24.5041 23.9449 0.99825
4.5 0.00130 0.3838 0.4334 150.0973 149.5271 0.99964""".splitlines()]
NN=ARG.get('N','80'); lam=P10(-arb(NN)); chi_lead=arb(0); chi_new=arb(0); epsW=arb(0); bad_new=arb(0); gmin,gmax=arb(9),arb(0); half=Q('0.00005')
for U,g,e44,e22,e24,X,as_ in T:
    g=Q(g); e44,e22,e24,X=[-arb(Q(v).mid(),half) for v in (e44,e22,e24,X)]
    al=arb(Q(as_).mid(),Q('0.000005'))
    u=e24-e44; V0=e44+e22-2*e24; aX=-X; r1=(u*u+8*X*X).sqrt(); r2=((u+V0)**2+8*X*X).sqrt()
    # levels of h_B-2e44 by m; third level of k_B/lambda^4 = least of the six others, after the shift that makes the lowest levels of m=1,2 zero
    E1=(3*u-r1)/2; E2=(5*u+V0-r2)/2; E3=4*u+2*V0
    lev=[E2-2*E1, u-E1, (3*u+r1)/2-E1, (3*u+V0)-E2, (5*u+V0+r2)/2-E2, E3+E1-2*E2]
    l3=min(lo(x) for x in lev)
    dm=-((-u)/r1+(u+V0)/r2)/2; de=(1-dm)/2; pm=((1+(-u)/r1)/2).sqrt(); pe=((1-(-u)/r1)/4).sqrt(); f13=((1+(u+V0)/r2)/2).sqrt(); f12=((1-(u+V0)/r2)/4).sqrt()
    re_=pm*f12+pe*f13; rm=2*pe*f12; J=aX*re_*(re_+2*al*al*rm)
    dV=V0*de*4*al*dm            # V'(alpha) derivative at alpha_*: -4 alpha |dm| V0 de
    ratio=-dV/(2*J); gmin=min(gmin,lo(ratio)); gmax=max(gmax,up(ratio))
    phi=6*(1+2*al*al)*(abs(e24)+aX); s1=phi/l3; C3=12*s1*phi; C10=54*s1*s1*phi+15*C3/l3*phi
    tb=4*(1+2*al); c2b=6*(16*tb**2/(4*g*g)+2*2*arb('4.4')/g*tb**2/(2*g))         # phi': two-block corrections of relative order lambda^2, six bonds
    cross=24*c2b*phi/l3                                                              # commutators of the leading two-block term with its correction, order lambda^10
    ct=arb('2.01')*C10/J; cn=arb('2.01')*(C10+cross)/J; e=(c2b+C3)/J
    chi_lead=max(chi_lead,up(ct)); chi_new=max(chi_new,up(cn)); epsW=max(epsW,up(e)); bad_new=max(bad_new,up(16*(C10+cross)/l3))
    print(f"  U={U}: l3 {float(l3):.2f} phi {l10(phi):.3f} C3 {l10(C3):.3f} C10 without cross term {l10(C10):.3f} phi' {l10(c2b):.3f} cross term {l10(cross):.3f} -> chi/l^4 {l10(cn):.3f} (without cross term {l10(ct):.3f}); eps/l^2 {l10(e):.3f}")
chk("chi/lambda^4 <= 10^10.7",chi_new,P10('10.7'))
chk("eps/lambda^2 <= 10^7.8",epsW,P10('7.8')); chk("density of bad blocks/lambda^6 <= 10^12",bad_new,P10(12))
print(f"  gamma/(alpha-alpha_*) in [{float(gmin):.4f},{float(gmax):.4f}]")
chk("0.95 <= gamma/(alpha-alpha_*)",arb('0.95'),gmin); chk("gamma/(alpha-alpha_*) <= 1.03",gmax,arb('1.03'))
# order >= 12 from Step 1: majorant recursion, orders 3,6,...; every part (P,D,V) gets the full norm; resolvent bound 4/g
g=arb('0.0013'); al=arb('1.01'); t0=6*4*(1+2*al); N0=30
V={3:t0}; R={3:t0}
bl=lambda k:k//3+1
for step in range(3,12,3):
    S=V.pop(step,arb(0))*4/g; new={}
    for src,isV in ((R,0),({**V,step:S*g/4},1)):
        for k,x in src.items():
            c=x; nb_=bl(k); i=0; kk=k
            while kk+step<=N0:
                i+=1; c=c*2*(bl(step)+bl(kk))*S/i; kk+=step; new[kk]=new.get(kk,arb(0))+2*c
    for k,x in new.items(): V[k]=V.get(k,arb(0))+x; R[k]=R.get(k,arb(0))+x
print("  Step 1, orders 12,15,..,30 (log10 of the norms):",[round(l10(R[k]),1) for k in range(12,31,3)])
chk("Step 1 constant of order 12 <= 10^25",R[12],P10(25))
# ------------------------------------------------------------------ 2. twist bound
print("2. TWIST BOUND")
tau=arb(ARG.get('tau','0.004')); beta=arb('0.0135')/tau; m=arb(613); chi=P10('10.7')*lam**4; eps=P10('7.8')*lam**2
chk("sites within graph distance 2m_* <= 12 m_*^3",(4*(2*m)**3+6*(2*m)**2+8*(2*m)+3)/3,12*m**3)
# quadratic forms: |Y|^2 per site: 12 = 6 bonds x norm 2, factor (1-24 s)^(-2) for imaginary time s<=tau/2
gam_hi=arb('1.03')*P10(-40); gam_lo=arb('0.95')*P10(50)*(arb(NN)/80)**6*lam**2
small=100*gam_hi+1000*eps*P10(1)
y2=2*((arb(12)+small)/(24+small)*(1/(1-(24+small)*tau/2)-1))/tau
chk("|Y|^2 exponent <= 13.2 tau per site",y2,arb('13.2'))
# all letters: hops; exchanges+diagonal+flips (6 bonds, norm <= gamma(1+2+1), sizes 1,2); boxes: a site lies in <= 27*3 boxes*... crude 1000 sets
hop=6*2*tau*beta*(2*arb('13.3')*tau).exp()*arb(1).exp()
rest_=6*4*gam_hi*tau*beta**2*(27*tau).exp()*arb(1).exp()+1000*2*eps*64*tau*beta**10*(12*arb('13.3')*tau).exp()*arb(6).exp()
chk("tree condition, all letters <= 1/2",hop+rest_,arb('0.5'))
estar=beta**(-m)/tau
chk("e_* <= 10^-321",estar,P10(-321))
def kap(g): return 36*m**4*g*(m/tau)+264*m**4*eps*((m/tau)**9+(m/tau)**2/g)
k_=max(up(36*m**5*gam_hi/tau+264*m**4*eps*((m/tau)**9+(m/tau)**2/gam_lo)),arb(0))
chk("kappa_0 (whole window) <= 10^-14",k_,P10(-14)); chk("Kotecky-Preiss: e*4kappa/(1-4kappa) <= 1/(2 m_*) at kappa=1/(44m_*)",arb(1).exp()*4/(44*m)/(1-4/(44*m)),1/(2*m))
chk("cluster sum: e*4/(1-4k) <= 22",arb(1).exp()*4/(1-4/(44*m)),arb(22))
c2=275*P10(-14)/tau
for g_ in ('-113','-33'): chk("kappa_0 at gamma=10^%s <= 10^-14"%g_,kap(P10(g_)),P10(-14))
# ---- every N>=80: x=N/80>=1, m_* = ceil(613 x) <= 614 x
print("  all N: x=N/80, m_*=ceil(613x)<=614x; each term is const*x^p*10^(-160 k (x-1)); it decreases for x>=1 if p < 160 k ln 10")
m4=arb(614); L10=arb(10).log()
t1=36*m4**5*arb('1.03')*P10(-40)/tau; t2=264*P10('7.8')*P10(-160)*m4**13/tau**9; t3=264*P10('7.8')*m4**6/(tau**2*arb('0.95')*P10(50))
chk("  sum of the three terms with 614 at x=1 <= 10^-13.9",t1+t2+t3,P10('-13.9'))
chk("  term 2 decreases: 13 < 160 ln 10",arb(13),160*L10); print("  term 1: power 5-6=-1, decreases; term 3: power 6-6=0, constant in N; the window for alpha is therefore inside for every N>=80")
chk("  e_*<=10^(-4N-1): 320x+1+log10(1/tau) <= 613x log10(beta), at x=1 and slope",arb(321)+(1/tau).log()/L10,613*beta.log()/L10); chk("  slope",arb(320),613*beta.log()/L10)
# ------------------------------------------------------------------ 3. modes, errors
print("3. MODES")
D=arb('1.4e-6'); e1=arb('5.5e-5'); n=arb('1.3e13'); M=arb('3.1e18'); s=P10('-131.1'); W0=e1/2*D*D
eq1=(arb('22.3')).sqrt()/n; eq2=arb('22.3')/n**2; es1=arb('10.95')/M; es2=arb('119.5')/M**2
def jack(n):   # exact check of the moment 6/(2n^2+1) for small n
    a=[0]*(2*n-1)
    for i in range(n):
        for j in range(n): a[i+j]+=1          # (1+..+z^{n-1})^2
    b=[sum(a[i]*a[i+k] for i in range(len(a)-k)) for k in (0,1)]
    return (2*b[0]-2*b[1])*(2*n*n+1)==6*b[0]
print("  Jackson moment exact for n=2..12:",all(jack(n_) for n_ in range(2,13)))
chk("E|q|^2 n^2 = 3*(pi^2/4)*3 <= 22.3",9*pi*pi/4,arb('22.3'))
chk("window: E|s|^2 M^2 <= 119.5 (from |Dv|<=0.7501/M, support 4M, Y_1>=M/4)",3*pi*pi/4*4*arb('0.7501')**2*4,arb('119.5')); chk("window: E|s| M <= 10.95",(3*pi*pi/4*16*arb('0.7501')**2).sqrt(),arb('10.95'))
I=acb.integral(lambda x,_: ((-x*x/2).exp()*(x*x/2).bessel_i(0))**3,0,40)
mean=2/pi.sqrt()*I.real+2/pi.sqrt()*(arb('1.001')/pi.sqrt())**3/(2*arb(40)**2)
print("  mean of w^(-1/2) <=",mean.str(8)); chk("mean of w^(-1/2) <= 0.912",mean,arb('0.912'))
# strength and measurement
B1=(4*n+3)*(4*n+3).sqrt()*arb('8.9'); S=4*M+4*n+10; nX=M**3*B1; Y=M**3/64
lin=arb('2.1')*s*nX*arb('6.01')*128*B1**2*(S+1)**3/Y
low=8*S**3/Y*(c2+(estar+2*chi)/s**2); comm=400*S**6*B1**2*chi.sqrt()/Y
print(f"  per direction: cubic error 10^{l10(lin):.2f}; lower bound 10^{l10(low):.2f}; commutators 10^{l10(comm):.1f}; s|X| 10^{l10(s*nX):.1f}")
chk("e_*+2chi <= 10^-271.2",estar+2*chi,P10('-271.2')); chk("c_2 <= 10^-9",c2,P10(-9)); chk("chi <= 10^-221",chi,P10(-221))
bphi=64*(pi*arb(3).sqrt()/arb('1e-8'))**8/M**5; chk("Phi(s) for |s|>=10^-8 <= 10^-20",bphi,P10(-20))
if "list-b" in ARG: boxes=[[[f1,f2,y1,y2,cs==1],[reg!="U",a,b_,c_]] for (f1,f2,cs,y1,y2),(reg,a,b_,c_) in json.load(open(os.path.join(HERE,"boxes_b_all.json")))["d3-half"]["boxes"]]
else: boxes=json.load(open(os.path.join(HERE,"boxes_a_all.json")))["d3-half"]
if "no-box" in ARG: boxes=boxes[1:]
wr={}; nsub=0
def worst(k,v,big=True):
    v=up(v) if big else lo(v)
    if k not in wr or (v>wr[k] if big else v<wr[k]): wr[k]=v
f0=arb('0.4998'); smooth_bad=0; budget=None; cover=[]
for (b,par) in boxes:
    f1,f2,y1,y2=[arb(v) for v in b[:4]]
    if not f2>f0: continue
    if f1<f0: f1=f0
    cover.append(tuple(Fraction(v) for v in b[:4]))
    sc,e_,k_0,nu=par
    for i in range(6):
        for j in range(6):
            nsub+=1
            f=iv(f1+(f2-f1)*i/6,f1+(f2-f1)*(i+1)/6); y=iv(y1+(y2-y1)*j/6,y1+(y2-y1)*(j+1)/6); r=f/2; z=1-f; z=iv(max(lo(z),arb(0)),max(up(z),arb(0)))
            fac=(f.log()*2/3).exp() if sc else arb(1); eta=arb(str(e_))*fac; kp=arb(str(k_0))*fac; nu_=arb(str(nu))
            G=r*(1-r)+y*r*r; a0=z*z-4*G*G; tail=6*z*(z+nu_*r+y*r/nu_)
            Mh=lambda om: 12*G-6*(1-om)*a0+tail
            M0,M1=Mh(arb(0)),Mh(arb(1)); Mmin=max(min(lo(M0),lo(M1)),lo(12*r*(1-r))); Mmax=max(up(M0),up(M1)+6)
            K=up(e1*Mmax/kp); tm=up(e1/Mmin/kp)
            for q in range(12):
                om=iv(up(eta)*q/12,up(eta)*(q+1)/12); t=eta-om; t=max(up(t),arb(0))+e1; Mo=Mh(om); K=max(K,up(t*Mo/kp)); tm=max(tm,up(t/(kp*max(lo(Mo),Mmin))))
            U0=2*(tm/6).sqrt(); c24=arb(24).sqrt()
            G1=4*K.sqrt()/(c24*Mmin); G0=4*K.sqrt()/(c24*Mmin**2)+2/(3*c24*(kp*e1*Mmin).sqrt())+4*(K/6).sqrt()/Mmin**2
            b1=2*U0*(1+4*eq2/W0)
            worst('GL',1/W0.sqrt()+arb(3).sqrt()/(3*e1)+4*arb(3).sqrt()/Mmin)      # |grad ln B|: 2 w^(1/2)/W <= W0^(-1/2), |grad omega|/eps_1, twice |grad ln Mhat|
            worst('K',K); worst('Mmin',Mmin,False); worst('Mmax',Mmax); worst('G1',G1); worst('G0',G0); worst('b1',b1); worst('U0',U0); worst('eta',eta,False)
            # a_sharp >= a_* for all W in [D^2, 3.1]
            w=lo(D*D); ratio=arb(0)
            while w<arb('3.1'):
                w2=w*arb('1.6'); Wv=w   # left side at the right end, right side at the left end
                L=((4*G1+G0*w2)*eq1+(G1/W0+G0)*eq2*2*w2.sqrt())/2
                Rr=e1/2/(4*kp*(z*z+arb('1.5')*K/w).sqrt())
                ratio=max(ratio,up(L/Rr)); w=lo(w2) if w>arb('1e-11') else lo(w*arb('1.05')) 
            worst('smooth',ratio)
            # smearing by the window, per direction; H1/W+G0 bounds |grad B|, B<=U1/sqrt W
            H1=4*G1+4*eq2*(G1/W0+G0); U1=2*U0*(1+4*eq2/W0); sm=arb(0); w=W0
            hs=Mmax/2*(U1**3).sqrt()*(1/W0.sqrt()).sqrt(); bs=b1
            while w<arb('3.1'):
                w2=w*4; q=w/4; Q4=lambda x,p:(x.log()*p).exp(); hi=w2*arb('2.25')
                gh=Mmax/2*((U1**3).sqrt()*Q4(q,arb(-3)/4)+arb('1.5')*U1.sqrt()*Q4(hi,arb(1)/4)*(H1/q+G0))+(U1**3).sqrt()*Q4(hi,arb(1)/4)
                tail_=4*es2/w
                s1_=8*U1.sqrt()*Q4(w2,arb(1)/4)*(gh*es1+2*hs*tail_)            # 16*(1/2)|f| E|h_{p+s}-h_p|
                gb=U1/q.sqrt()+hi.sqrt()*(H1/q+G0)                               # |grad beta|, |s|<=sqrt W
                db=gb*es1+2*bs*tail_; ds=2*w2.sqrt()*es1+2*es2
                s2_=db*2*w2.sqrt()+db*1*0+2*bs*ds+2*bs*2*tail_+gb*2*es2          # z<=1, sum mu<=1/2: 2 z sum mu E|..| with |(bq-bp)(2sp+(sq-sp))+2bp(sq-sp)|
                s3_=arb('0.7501')*(2*bs*Mmax*db+2*bs*bs*2*(3*es1))              # |grad Mhat|<=2 sqrt3
                sm=max(sm,up(s1_+s2_+s3_)); w=lo(w2)
            sm=sm+2*72*bphi+P10(-25); worst('smear',sm)
            err=3*(lin+low+comm+sm)
            loss1=e1*(K/6).sqrt()*mean/eta; loss2=kp*err/(4*eta)+P10(-7)/eta
            avail=(arb('0.0903')-arb('0.0801'))*lo(r*(1-r)); worst('loss_eps1',loss1/avail); worst('loss_err',loss2/avail); worst('sum12',(loss1+loss2)/avail)
xs=sorted({Fraction(4998,10000)}|{x for c in cover for x in c[:2] if x>Fraction(4998,10000)}); ys=sorted({x for c in cover for x in c[2:]}); full=(xs[-1],ys[0],ys[-1])==(1,0,1) and all(any(c[0]<=a and b_<=c[1] and c[2]<=p and q_<=c[3] for c in cover) for a,b_ in zip(xs,xs[1:]) for p,q_ in zip(ys,ys[1:]))
print("  boxes used",len(cover),"sub-boxes",nsub,"; they cover 0.4998<=2r<=1, 0<=y<=1:",full); allok&=full
print("  worst values:",{k:v.str(6,radius=False) for k,v in wr.items()})
chk("K <= 149",wr['K'],arb(149)); chk("2.249 <= Mhat",arb('2.249'),wr['Mmin']); chk("Mhat <= 13.9",wr['Mmax'],arb('13.9')); chk("|s|B <= 8.9",wr['b1'],arb('8.9')); chk("G_1 <= 4.4",wr['G1'],arb('4.4')); chk("G_0 <= 141",wr['G0'],arb(141))
chk("ratio of B at two points with |p-q|<=10^-8 <= 33.97",(wr['GL']*arb('1e-8')).exp(),arb('33.97'))
chk("smoothing: a_sharp >= a_* where w>=D^2 (ratio <= 1)",wr['smooth'],arb(1))
# ------------------------------------------------------------------ 4. shells and corners
print("4. SHELLS")
Dp=arb('1.001')*D; dm=Dp/2; ff=1-2*dm; sc1=arb(1).sin()**2
gain=arb(8)/3*(1-(2*dm)**2)*sc1**3/64/36*ff**6
nx=arb('0.5')/ff; row=4/ff
chk("gain constant >= 3.8e-4",arb('3.8e-4'),gain); chk("|X| d^3 <= 0.502",nx,arb('0.502')); chk("row sums <= 4.01",row,arb('4.01'))
side=arb('2.62'); chk("side of a region * d: 1/2+2+... <= 2.62",arb('2.5')+20*dm,side)
def A_first(gain,nx,row,th):      # theta=th d^3: A^2 <= coefficient d^2
    e_a=arb(128)*row**2*arb('6.01')*(side+dm)**3/(16*nx**2); e_j=arb(128)*row**2*2/8/(16*nx**2)
    si=th*(1-(th*dm**3)**2/6)
    return (e_a/th+e_j*dm**3+th/8+8*side**3*c2*th)*2*nx/gain*(th/si)
a1=A_first(arb('3.8e-4'),arb('0.502'),arb('4.01'),arb(661)).sqrt(); chk("shell constant <= 719",a1,arb(719))
# part with e=e_*+2chi: theta=34 sqrt e when that is larger: theta/8+8*2.62^3 e/theta
a2=((arb(34)/8+8*side**3/34+8*side**3*c2*34)*2*arb('0.502')/arb('3.8e-4')).sqrt(); a2b=(8*side**3/34*2*arb('0.502')/arb('3.8e-4')).sqrt()
chk("shell constant of e^(1/4) <= 163",a2,arb(163))
et=estar+2*chi; dmin=lam/20
sh=719*Dp; sh2=163*et.sqrt().sqrt()/dmin.sqrt()/(1-1/arb(2).sqrt())
print(f"  shells: {sh.str(5)} and 10^{l10(sh2):.2f}; number of shells about {int(float((Dp/(lam/10)).log()/arb(2).log()))+1}")
chk("all shells <= 1.06e-3",sh+sh2,arb('1.06e-3'))
# corners: g carried to (pi,0,0),(0,pi,0); all terms >=0; |X|<=8 m'^3 <= d^-3, row sums <= 8 ; gain 16 mu^2 sinc^6/64 cos-term>=1-2d^2..
cg=arb(16)*(1-(2*dm)**2)*sc1**3/64*ff**6; th=arb(700); 
c_=((arb(128)*64*arb('6.01')*(side+dm)**3/16/th+arb(128)*64*2/8/16*dm**3+th/8+8*side**3*c2*th)*2/cg).sqrt()
mu1=c_*dm*dm.sqrt()+(et.sqrt()*200).sqrt()/dmin.sqrt()*0
print(f"  corners: mu_1 <= {c_.str(5)} d^(3/2) = 10^{l10(mu1):.2f}"); chk("corners <= 2e-7",mu1,arb('2e-7'))
# the common budget
av=(arb('0.0903')-arb('0.0801'))*arb('0.2499')*arb('0.7501')
tot=wr['sum12']+(sh+sh2+3*arb('2e-7'))/av
print(f"  budget (parts of {av.str(5)}): eps_1 {wr['loss_eps1'].str(4)}, err {wr['loss_err'].str(4)}, shells {((sh+sh2)/av).str(4)}, corners {(3*arb('2e-7')/av).str(3)}")
chk("sum of all losses <= available",tot,arb(1))
chk("sum against integral: 10^40*2 pi 3^(1/2)/L <= 10^-39 for L>=110/lambda",P10(40)*2*pi*arb(3).sqrt()*lam/110,P10(-39)); chk("region side 2*2.62/dmin <= 110/lambda",2*side/dmin,110/lam); chk("(4chi+2e_*)/gamma <= 10^-150",(4*chi+2*estar)/gam_lo,P10(-150))
# the condition that decides
print(f"  condition 2chi <= 10^-271.2 - 10^-300: N >= {float((arb('271.2')+arb(2).log()/L10+arb('10.7'))/4):.2f}")
if NN=='80':
    lam7=P10(-71); chk("N=71: e_* + 2chi <= 10^-271.2 with m_*=530",beta**(-530)/tau+2*P10('10.7')*lam7**4,P10('-271.2'))
    mm=arb(530); chk("N=71: kappa_0 <= 10^-14 on the window",36*mm**5*arb('1.03')*P10(-40)/tau+264*mm**4*P10('7.8')*lam7**2*(mm/tau)**9+264*mm**6*P10('7.8')/(tau**2*arb('0.95')*P10(50)*(arb(71)/80)**6),P10(-14))
rows.sort(); print("tightest:"); [print(f"   {a:.4f}  {n_}") for a,n_,o in rows[:9]]
if not allok: print("REFUSED: not all inequalities hold")
print("RESULT constants_ball","OK" if allok else "FAIL"); sys.exit(0 if allok else 1)
