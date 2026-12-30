# Program 2: eps_P, slope and shift evaluated from the text of the paper in ball arithmetic (python-flint, Arb, 200 bits). It shares the formulas with bound.py, not the code and not the library.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss
guard()
from math import comb, factorial as fac
from flint import arb, ctx
ctx.prec = 200
A = lambda s, r='0': arb(s, r) if isinstance(s, str) else arb(s)
def U(x): return float(x.mid())+float(x.rad())          # upper end (for printing and for choosing the worst cell)
def Lo(x): return float(x.mid())-float(x.rad())
pi = arb.pi(); e = lambda x: arb(x).exp(); s = lambda x: arb(x).sqrt()
hb = A('1.054571817e-34','1e-43'); w0 = 2*pi*A('1420405751.768'); mue = A('9.2847646917e-24'); mun = A('1.41060679545e-26')
p, m = (mue+mun)/hb, (mue-mun)/hb; M = A('1.6735328e-27','2e-33'); hM = hb/M; k = w0/299792458
a0, qe, mr = A('5.29465409e-11'), A('1.602176634e-19'), A('9.10442521e-31'); vat, tat = hb/(mr*a0), mr*a0**2/hb; Bau, Eau, Mt = hb/(qe*a0**2), hb**2/(mr*a0**3*qe), M/mr
def Nn(kind, j, w):                                      # Lemma 3.2
    if kind == '1': return [s(2*pi)*w, arb(2), 4*e(arb(-1)/2)/w, 2*(1+4*e(arb(-3)/2))/w**2][j] if j < 4 else s(2*pi*fac(j))*w**(1-j)
    if kind == '2':
        o = 1
        for i in range(1, 2*j, 2): o *= i
        return s(s(pi)*w*o/(2*w*w)**j)
    if kind == 's': return [arb(1), e(arb(-1)/2)/w][j] if j < 2 else A('1.0865')*s(fac(j))*w**(-j)
    if kind == 'm': return 2*w*w if j == 0 else s(2*pi*fac(j))*w**(2-j)
def ser(which, i, j, kind, w, r, n0=0):                   # Lemma 3.3; which: z (B_z), r (B_rho), a (A_phi)
    tot = arb(0)
    for n in range(n0, 16):
        d = 2*n if which == 'z' else 2*n+1
        if d < i: continue
        c = arb(fac(d)//fac(d-i))*r**(d-i)/(arb(4)**n*(fac(n)**2 if which == 'z' else 2*fac(n)*fac(n+1)))
        t = c*sum((comb(n,l)*k**(2*(n-l))*Nn(kind, j+(which == 'r')+2*l, w) for l in range(n+1)), arb(0)); tot += t
    return tot+t                                         # last term once more as remainder (ratio of terms far below 1/2)
def cell(v, v0='1000', w='0.025', L='1', B0='0.2e-6', bz='1e-9', bp='0.1e-9', l='0.05', rb='1e-3', sg='1e-4', vp='1'):
    v0,w,L,B0,bz,bp,l,rb,sg,vp = [A(x) for x in (v0,w,L,B0,bz,bp,l,rb,sg,vp)]
    r = rb+20*sg; b1 = pi/2*v0/(s(2*pi)*w*p); D0 = 6*w; T = L/v; Tt = (L+2*D0)/v; Dl = pi/2*v0/L; Z = 2*p*p*B0*B0/w0; n0 = Z/2; X1 = A('1.1')*Dl+2*Z
    dB = s(bz**2+bp**2); f = p*b1*(ser('z',0,0,'s',w,r)+ser('r',0,0,'s',w,r)); Fs = p*(B0+dB); one = A('1.0001')+8*p*(Fs+f)/(w0*m)
    F = lambda i,j,kk='1': ser('z',i,j,kk,w,r)+ser('r',i,j,kk,w,r); H = lambda i,j: one*p*b1/(2*v)*F(i,j)
    Lam = max([1/l]+[(F(i,n-i,'s')/F(0,0,'s')).root(n) for n in range(1,5) for i in range(n+1)], key=U)
    ip, iz, j0 = H(1,0), H(0,1), H(0,0); st = one*m*dB*Tt/l
    l2 = 4*(p*p/w0)*((B0+dB+f/p)*k*k*f/p+3*(2*(Lam*f/p)**2+2*(dB/l)**2))*Tt*A('1.0001')
    I = lambda a,n: n*(iz if a == 2 else ip)+st
    P = {}
    P['recoil'] = hM/2*((k*k*j0*one+l2+sum((I(a,1)**2 for a in range(3)),arb(0)))*L/v+(2*k*k*j0*one+l2+sum((I(a,2)**2 for a in range(3)),arb(0)))*2*D0/v)
    tau = hM/(2*sg); th = hM*Tt/(2*sg**2); rt = s(1+th**2); sI = I(0,2)*2+I(2,2); sq2 = 2*I(0,2)**2+I(2,2)**2
    I2 = max([2*H(2,0),2*H(1,1),2*H(0,2)],key=U)+one*m*dB*Tt/l**2+l2; I3 = max([2*H(i,3-i) for i in range(4)],key=U)+2*one*m*dB*Tt/l**3+3*Lam*l2
    P['second'] = Tt*(s(3)*tau**2*Tt*(9*I2+2*sI**2)+hM/2*tau*Tt*(9*I3+9*I2*sI+sI*sq2))
    Jp, Jz = ip*Tt+st*Tt, iz*Tt+st*Tt
    izz = (X1+m*bp+A('2e-7')*p*b1+8*p*p*(B0+dB)*dB/w0+vp*(2*ip+st))/v
    P['weyl'] = hM*rt*(4*I(0,2)*Jp+izz*Jz+I(2,2)*Jz+(k*k*j0+l2)*Tt); P['third'] = tau**2*(2*Jp+Jz)**2
    def osc(f, t):
        V = v+vp; g1 = (Fs+f*5/4)/w0; g1p = Lam*(p*dB+f*5/4)/w0; X = X1+2*Fs+f; Y = Fs+f*3/2; g2 = pi/(2*w0)*(V*g1p+g1*(X+Y))*A('1.0001'); h = 2*(Fs+f)**2/w0
        return (3*V*Lam*g2+g2*(X+Y+h)+g1*h+3*(3*Lam*g2+g1p)*(2*tau+hM*sI)+hM*3/2*(3*Lam)**2*(g2+g1p/Lam))*t, g2
    o1, _ = osc(f, 4*D0/v); o2, g2t = osc(f*A('1e-4'), Tt); P['osc'] = o1+o2
    a = p*B0/w0; ends = 2*a**3+A('0.505')*a*a+2*a*X1/w0+p*dB/w0+A('1.25e-7')*f/w0+g2t; P['ends'] = ends
    # atom, Section 4
    z, zs = A('16.125').sqrt(), arb(180).sqrt(); Es = w0*b1*ser('a',0,0,'s',w,r)/Eau; b = (B0+dB+f/p)/Bau; V1 = (v+vp)*A('1.001')/vat; TZ, TT = 4*D0/v/tat, Tt/tat; wa = w0*tat
    b_1, b_2 = 2*(dB/l+Lam*f/p)*a0/Bau, 3*(dB/l**2+Lam**2*f/p)*a0**2/Bau; q = w0*b1/Eau
    dz, dp_ = q*ser('a',0,1,'s',w,r)*a0, 2*q*ser('a',1,0,'s',w,r)*a0; e2 = q*a0**2*(4*ser('a',2,0,'s',w,r)+4*ser('a',1,1,'s',w,r)+ser('a',0,2,'s',w,r))
    n00, n01 = ser('a',0,0,'2',w,r), ser('a',0,1,'2',w,r); E2 = q*q*(n00**2+4*20*sg*n00*n01)*2/v/tat; mo = b*V1; S1 = Es*TZ+mo*TT; ka = k*a0; small = dz+dp_+e2+b_1+b_2+b*b
    at = 10*(b_1*V1+b_2+b*b_1+b*b+e2)*TT
    at += zs*A('1.001')*(E2+2*Es*b*V1*TZ+mo**2*TT)+z*b/2*S1*(1+8*wa/3)+arb(8)/3*z*wa**2*S1
    at += z*A('1.0001')*(V1*dz*TZ+(2*vp+4*tau+4*hM*sI)/vat*dp_*TZ+ka**2*S1/(2*Mt)+b_1*V1**2*TT+b*b_1*TT/Mt)+2*wa*A('0.53')*b_1*TT*911
    at += 20*A('4.3e6')*((Es+mo+b+small)*small+V1*(b_2+e2+b*b_1)+(b+small)*b_2+wa*(b_2+V1*b_1)+4*wa**2*small)*TT
    P['atom'] = at; ae = z*A('1.001')*(Es*A('1e-5')+mo)+2*A('4.3e6')*small; P['atomend'] = ae
    BS = p*p/(8*w0)*b1**2*F(0,0,'2')**2*2/v*A('1.0001'); P['BS'] = BS
    P['static'] = (p*p/w0)*(2*B0*bz+dB**2)*Tt+2*p*m/(w0*v)*bp*b1*ser('r',0,0,'1',w,r)+2*n0*X1/w0*Tt
    R = p*b1/(2*v)*ser('r',0,0,'1',w,r)/r; sr = sg*rt; rh = s(rb**2+2*rb*sr*s(pi/2)+2*sr**2); Q = (2*R*rh+m*bp*Tt)*A('1.001')
    o = m/w0*(B0+bz)*2*R*rh+p*p/w0*(B0+bz)*bp*Tt+4*m/w0*bp*j0+2*BS; P['perp'] = 2*n0*Tt*Q**2/4+2*p*p*bp**2*Tt/w0+2*Q*o
    eta = A('1.001')*(P['recoil']+P['second']+P['osc']+ends+at+ae)
    eP = 2*eta+eta**2+A('2.001')*(ends+ae)+P['weyl']+P['third']+BS+P['static']+P['perp']
    kap = ser('z',0,0,'1',w,r,1)/Nn('1',0,w)+A('1e-6'); t0 = pi/2*v0/v; ep = p*b1/v**2*ser('z',0,0,'m',w,r)
    s2 = min([(t0*(1-kap)).sin()**2,(t0*(1+kap)).sin()**2],key=Lo); se = min([(A('0.9')*Dl*T).sin(),(A('1.1')*Dl*T).sin()],key=Lo)
    slope = T/2*s2*se-ep*(1+A('1.1')*Dl*T)-Tt*Q**2
    P.update(eP=eP, slopeT=slope/T, x=eP/slope, rel=eP/slope/w0, naive=eP, fr0=kap*t0+Q**2+eP, frD=Dl*ep, Z=Z/w0)
    return P
def table(cells, **ch):
    W = {}
    for c, h in cells:
        P = cell(arb(c, h), **ch)
        for q, x in P.items(): W[q] = min(W.get(q, 9.), Lo(x)) if q == 'slopeT' else max(W.get(q, 0.), U(x))
    return W
A5 = [(902.5+5*i, 2.5) for i in range(40)]
for name, cells, ch in (('A', A5, {}), ('A1', [(1000., 0.)], {}), ('A2', [(1000., 0.)], dict(bz='0', bp='0')), ('B', A5, dict(B0='1e-6', bz='1e-8', bp='1e-9')), ('C', A5, dict(L='0.5')), ('D', [(270.75+1.5*i, .75) for i in range(40)], dict(v0='300', vp='0.3')), ('E', A5, dict(rb='3e-3'))):
    W = table(cells, **ch)
    print(name, 'eps_P %.3e slope/T %.4f shift %.3e rad/s = %.3e w0 | (a) %.4f + %.4f |eps|/Delta | Z/w0 %.4e' % (W['eP'], W['slopeT'], W['x'], W['rel'], W['fr0'], W['frD'], W['Z']))
    if name in 'A': print('   ', ', '.join('%s %.2e' % (q, W[q]) for q in ('BS','static','perp','weyl','recoil','second','third','osc','ends','atom','atomend')), '| eps_P/(slope x 1 ms) = %.2e w0' % (W['eP']/W['slopeT']/1e-3/8.92467e9))
print('RESULT done')
