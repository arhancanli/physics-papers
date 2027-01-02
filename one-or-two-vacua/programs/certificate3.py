# THIRD CERTIFICATE. Written by another reader from the statements of the paper alone, without use of certificate.py and certificate2.py (their text was read only afterwards).
# Interval arithmetic of mpmath. Integrals of (y/sin y)^p by power series with positive coefficients; momentum sums by comparison with K_1. Units m = 1, g = 1/M. Writes ALL OK or FAIL.
import sys
from mpmath import iv, mp, mpf, bernoulli
iv.prec=100; mp.prec=100
I=iv.mpf; pi=iv.pi; H=pi/2
def hi(x): return I(x.b)
def lo(x): return I(x.a)
def mx(*v): return max((hi(x) for x in v), key=lambda t:mpf(t.b))
def le(x,c): return mpf(x.b)<=mpf(I(c).a)
def f6(x): return float(mpf(x.b))
ok=True
def chk(name,x,c):
    global ok
    r=le(x,c); ok&=r; print(("ok  " if r else "FAIL ")+name, "value<= %.6g  claimed %.6g"%(f6(x),float(c)))
# --- series: y/sin y = sum c_k y^2k
K=45
c=[I(1)]+[I(abs(bernoulli(2*k)))*2*(I(2)**(2*k-1)-1)/iv.factorial(2*k) for k in range(1,K+1)]
def mul(a,b): return [sum((a[i]*b[k-i] for i in range(k+1)),I(0)) for k in range(K+1)]
c2=mul(c,c); c4=mul(c2,c2)
tail2=hi(H**2-sum(c2[k]*H**(2*k) for k in range(K+1))); tail4=hi(H**4-sum(c4[k]*H**(2*k) for k in range(K+1)))
print("tails",f6(tail2),f6(tail4))
def A(co,t,Y): return hi(sum(co[k]*Y**(2*k+1)/(2*k+1) for k in range(K+1))+t*Y)           # int_0^Y
def B4(Y): return hi(1/Y-1/H+sum(c4[k]*(H**(2*k-1)-Y**(2*k-1))/(2*k-1) for k in range(1,K+1))+tail4*H)
def D2(Y): return hi(iv.log(H/Y)+sum(c2[k]*(H**(2*k)-Y**(2*k))/(2*k) for k in range(1,K+1))+tail2*H)
q=I('0.1812'); ks=q*16
# c1
best=I(0)
for i in range(4000):
    s=I([mpf(i)/4000,mpf(i+1)/4000]); g=s*(1-lo(s))**2*iv.sqrt(1-lo(s)**2)/(32*iv.sqrt(2)); best=mx(best,hi(hi(s)*(1-lo(s))**2*iv.sqrt(1-lo(s)**2)/(32*iv.sqrt(2))))
chk("c1",best,'0.0032')
# 0.3624: sup sin^2(D/2)/D
best=I(0)
for i in range(40000):
    a=pi*i/40000; b=pi*(i+1)/40000
    best=mx(best, (iv.sin(b/2)**2/a) if i else I(0.01))
chk("sin^2(D/2)/|D|",best,'0.3624')
# c2 integral and variation; S sum
def cells():
    e=[mpf(0)]+[mp.exp(mpf(-12)+mpf(j)*(mp.log(1.75)+12)/700) for j in range(701)]; e[-1]=mpf('1.75'); return e
E=cells(); F=I(0); TV=I(0); SS=I(0); arg=None
p4=(H**4)/256
for j in range(len(E)-1):
    a1,a2=I(E[j]),I(E[j+1]); Y1=ks*a1/2; Y2=ks*a2/2
    if mpf(Y2.b)<mpf(H.a):
        t1=2/a2*A(c4,tail4,hi(Y2))/256
        sec=hi(1/ks+(a2/2)*(sum(c4[k]*H**(2*k-1)/(2*k-1) for k in range(1,K+1))+tail4*H)-a1/pi)
        if j: sec=min(sec,hi(a2/2*B4(lo(Y1))),key=lambda t:mpf(t.b))
        v=(t1+q*q*sec)/pi
        s1=2/a2*A(c2,tail2,hi(Y2))/16
        s=(s1+q*D2(lo(Y1)))/pi if j else None
    else:
        v=(2/a1*A(c4,tail4,H)/256+ (q*q*a2/2*B4(lo(Y1)) if mpf(Y1.a)<mpf(H.b) else 0))/pi
        s=(2/a1*A(c2,tail2,H)/16+(q*D2(lo(Y1)) if mpf(Y1.a)<mpf(H.b) else 0))/pi
    F=mx(F,v)
    y0=I('1.1656')
    if mpf(Y1.a)>=mpf(y0.b): tv=2*(p4-I(1)/256); tv2=2*(H**2-1)/16
    else:
        Yy=hi(Y2); r=Yy/iv.sin(Yy)
        tv=2*(2*r**4/256+H**4*q*q*a2*a2/pi**2-I(1)/256); tv2=2*(2*r**2/16+H**2*q*a2/pi-I(1)/16)
        if mpf(Y2.b)>mpf(y0.a): tv=mx(tv,2*(p4-I(1)/256)); tv2=mx(tv2,2*(H**2-1)/16)
    TV=mx(TV,tv)
    if j:
        rho=(1-1/iv.sqrt(1+1/(2*lo(a1)**2)))/2
        tot=s+tv2/I('35.7')+rho**2/4
        if mpf(hi(tot).b)>mpf(SS.b): SS=hi(tot); arg=(float(E[j]),f6(s),f6(tv2))
chk("c2 integral",F,'0.0092'); chk("c2 variation",TV,'0.067'); chk("sum S + rho^2/4",SS,'0.86'); print("   at",arg)
# small spacing lemma
k1=iv.exp(8); a=iv.exp(-12); Y=k1*a/2
chk("0.458", q/pi*(1+iv.log(k1/ks))*(Y/iv.sin(Y))**2,'0.458')
m1=(2*q*iv.sqrt(pi)/(I('0.81')*pi)*2); m2=iv.sqrt(q)*4/(I('0.81')*pi)*2*iv.sqrt(1+1/I('37.5'))
chk("minus k-hat ratio", -iv.sin(pi/4)/(pi/4), -0.9)
fine=1+2*pi/I('37.5')/k1   # first term of a decreasing sum
mid=fine*(m1+m2)/iv.sqrt(k1)+fine/(pi*I('0.81')*k1)
chk("middle momenta",mid,'0.0343')
hib=2*q/pi*(pi/4+iv.log(2)/2); chk("high momenta pairs",hib,'0.1307')
J34=sum(iv.sqrt(pi/4+pi/4*(i+1)/400)/iv.sin(pi/4+pi/4*i/400)**2*pi/1600 for i in range(400))
Rk=1/pi*2*iv.sqrt(q)*2*iv.sqrt(1+1/I('37.5'))*iv.sqrt(a/2)*J34
tk=(a/4)*iv.sqrt(q*pi/a)/iv.sqrt(2)/iv.sqrt(I('37.5')) + (a/4)*(2*iv.sqrt(1+1/I('37.5'))+iv.sqrt(q*pi/a))*iv.sqrt(2)/iv.sqrt(I('37.5')); Nq=2*a*a/4/(pi)*(2/a)
chk("R_k, t_k, N_q high",Rk+tk+Nq,'0.0019'); chk("total",mid+hib+Rk+tk+Nq,'0.168')
# contour Delta
def Delta(y):
    t=y*y/4; s=I(0); b=I(1); 
    for j in range(1,401):
        b=b*(2*j)*(2*j-1)/(j*j); s+=I(j)/8*b*b*t**j
    return hi(s+ b*b*t**400*401/8/(1-16*t*I(402)/401)*1)
chk("Delta(0.482)",Delta(I('0.482')),'0.4986'); chk("Delta(1/3.5)",Delta(1/I('3.5')),'0.016'); chk("1/(2*1.0374)",1/(2*I('1.0374')),'0.482')
ms=iv.log(I('1.75')+iv.sqrt(1+I('1.75')**2))/I('1.75'); chk("-m_*",-ms,-0.7576)
# ---- the numbers at the start, the doubling rule, the gap, the mean field ----
iv.prec=300; mp.prec=300; pi=iv.pi; H=pi/2
U=lambda x:I(mpf(x.b)); D=lambda x:I(mpf(x.a)); F=lambda x:float(mpf(x.b)); G_=lambda x:float(mpf(x.a))
def mx(*v): return max((U(I(x)) for x in v),key=lambda t:mpf(t.b))
def mn(*v): return min((D(I(x)) for x in v),key=lambda t:mpf(t.a))
ms=I('0.7575'); c1=I('0.0032'); A2=I('1.75')
def eps(L): return 100*L**2*iv.exp(-ms*(L-A2))
def delta(g2,L,s,eta):
    D1=2*(1-eta)-I('0.46')*g2*L-s; D2=4*(1-eta)-I('0.63')*g2*L-s
    if mpf(D1.a)<0.5: return None
    c2=I('0.0092')+I('0.067')/L
    return g2**2*L/4*((I(1)/16+(I('0.25')+iv.sqrt(c1))**2)/D1+4*c2/D2+I('1e-6')), D1
def rho(t,g2,L,s,eta):
    A=t*g2*L; D1=2*(1-eta)-I('0.46')*g2*L-s
    r=2*sum(iv.exp(-A/2*(1-g2/(4*D1))*j*(j+1)) for j in range(1,12))*(1+I('1e-9'))
    c=t*eta; S=(L/2)*(1+1/c)*iv.exp(-c)+iv.exp(-c)
    return r+iv.exp(-t*(s-g2*L/8))*(1+iv.sqrt(2*pi/A))*iv.exp(2*S)
s0,eta0=I('0.15'),I('0.05')
def start(M,cells=40):
    M=I(M); g2=1/M**2; out=[I(0)]*5; ex={}
    for i in range(cells):
        L=1.5*M+I([mpf(3.5)*i/cells,mpf(3.5)*(i+1)/cells]); b=I('10.5')/(g2*L); 
        y=b*delta(g2,L,s0,eta0)[0]; e=b*eps(L); r1=rho(b,g2,L,s0,eta0)
        p=1-iv.exp(-2*y-4*e)/(1+r1/2)**2
        rn=I([1,mpf((I(23)/22).b)]); L2=2*L*rn
        d2=delta(g2,L2,s0,eta0)[0]
        o=(1-iv.exp(-b*d2/2-e)+rho(b/2,g2,L2,s0,eta0))*iv.exp(b*d2/2+e/2)*(iv.exp(y+3*e)*(1+r1/2))**(I(23)/22)
        p,o=U(p),U(o)
        Y=lambda z:((1-p)*z**2/2-1)/(z-1)
        z1=2-o; z2=2/(1-p)
        d=U(1-Y(z1)); u=mx(z1-1-Y(z1),z2-1-Y(z2))
        f=iv.exp(2*y+4*e)
        e1=(y+2*e)**2/4+2*f**2*r1**2; e2=(y+2*e)**2+2*f**2*rho(2*b,g2,L,s0,eta0)**2; v=2*rho(b,g2,2*L,s0,eta0)
        out=[mx(x,w) for x,w in zip(out,(u,d,e1,e2,v))]
        for k,w in (('y',y),('p',p),('o',o)): ex[k]=mx(ex.get(k,I(0)),w)
    return out,ex
def squeeze(S1,S2,G):
    if mpf(G.b)>=0.25 or mpf(S1.b)>=mpf((3-2*G).a): raise ValueError('squeeze')
    s=U(G/(1-2*G)); return s, D(iv.sqrt((S2-s*s)/2)), D(iv.sqrt(S2-s*s-1))
def R(v,e,t,both=True):
    if mpf(v.b)>0.04 or mpf(t.b)>=0.55: raise ValueError('tail')
    r=I('0.4')
    for _ in range(400):
        q=[r,(v*(1-r)+e*t*t/(1-r))/(1-r-t)]
        if both: q.append((v+3*r*r+(e*t*t+2*t*r*r)/(1-r)**2)/2)
        n=min((U(x) for x in q),key=lambda z:mpf(z.b))
        if mpf(n.b)>=mpf(r.b): break
        r=n
    return r
def step(u,d,e1,e2,v,n0,second=True):
    nu=2+I(1)/n0; c=1-d
    S1=(1+e1)*(2+u)**2/2; S2=(1-v)*(1+c*c)**2/2; Gg=S1-S2
    if second and mpf((2*(1-v)*c*(1+c*c)).a)>=mpf(((1+e1)*(2+u)).b): Gg=(1+e1)*(2-d+u)**2/2-S2
    s,x0,x1=squeeze(S1,S2,U(Gg))
    o=1-c**nu+u**2
    if mpf((x0**nu+x1**nu-s**2-o*o).a)<=0: raise ValueError('star')
    x=1-(s*s+o*o)/x0**nu; q=D(x); dn=U(1-x); z=U(s/x0); un=U(z*z)
    t1=U((2+s*s)/(1+c*c)**2); t2=D(1-((1+v)/(1-v))**2/2)
    def st3(t2):
        S1=(1+e2)*(2+z)**2/2; S2=t2*(1+q)**2; Gg=S1-S2; rq=iv.sqrt(q)
        if second and mpf((4*t2*rq*(1+q)).a)>=mpf(((1+e2)*(2+z)).b): Gg=(1+e2)*(1+rq+z)**2/2-S2
        ss,_,_=squeeze(S1,S2,U(Gg)); return ss,U(2*(2+ss*ss)/(1+q)**2-1)
    ss,e1n=st3(t2); r=R(v,e1n,t1,second); rp=U(2*r*r/(1-v))
    for _ in range(4 if second else 0):
        t2b=D((1-rp)**2/2)
        if mpf(t2b.a)>mpf(t2.a):
            t2=t2b; ss,e1n=st3(t2); r=R(v,e1n,t1,second); rp=U(2*r*r/(1-v))
    E=1+e1n-(1-rp)**2; e2n=U(4*E/(1-rp)**2+8*rp**4/(1-rp)**4)
    v4=U(1-(S2-s*s)**2/(2+u**4)**2); t4=U((2+s**4)/(1+c**4)**2); e4=U(2*(2+ss**4)/(1+q*q)**2-1)
    r4=R(v4,e4,t4,second); r4p=U(2*r4*r4/(1-v4)); vn=U(1-(1-r4p)**2)
    return [un,dn,e1n,e2n,vn]
def run(x,n0=22,second=True,k=8):
    h=[mx(*x)]
    for j in range(k):
        x=[U(I(t)) for t in step(*x,n0*2**j,second)]; h.append(mx(*x))
        if F(h[-1])<1e-60: break
    return h
def factor(x,second=True):
    lo_,hi_=0.5,64.
    for _ in range(40):
        m=(lo_+hi_)/2
        try: h=run([t*m for t in x],second=second); good=F(h[-1])<1e-12
        except ValueError: good=False
        lo_,hi_=(m,hi_) if good else (lo_,m)
    return lo_
def field(M,half=8,cells=20):
    M=I(M); g2=1/M**2; worst=None
    for i in range(cells):
        L=1.5*M+I([mpf(3.5)*i/cells,mpf(3.5)*(i+1)/cells]); L3=I([mpf((32*L-3.5).a),mpf((32*L).b)]); best=None
        sg2=1/(half*L); sg=iv.sqrt(sg2)
        for s in ('0.3','0.4','0.45','0.5','0.6'):
            s=I(s); r=delta(g2,L3,s,I(0))
            if r is None: continue
            gap=mn(g2*L3*(1-3*g2),s-g2*L3/8)
            if mpf(gap.a)<=0: continue
            z=(r[0]+2*eps(L3))/gap
            G3=D(I('0.25')-1.5*sg2-I('7.2')*sg*iv.sqrt(z)-2*z)
            if best is None or mpf(G3.a)>mpf(best.a): best=G3
        worst=best if worst is None else mn(worst,best)
    return worst
def losses(h,x):                            # Section 8, (A) to (C), from the largest number mu_j of each step; |m_0-m_1| <= 2 is enough
    w=lambda j:(I('3.5')*x[j][1]+3*x[j][0]**I('0.9')); far=lambda j:(I('3.5')*x[j][1]+3*x[j][0]**I('0.43')); two=lambda j:(902*h[j]**2+41*h[j])
    t=two(3)+far(4)
    for j in range(4,8): t+=w(j)+30*h[j]+6*iv.sqrt(h[j])+two(j)+far(j+1)
    return U(t+I('1e-9'))
TABLE={25:(4.41e-4,1.12e-3,7.10e-4,2.24e-3,2.92e-3,3.3,.478,.17),26:(4.07e-4,9.37e-4,5.77e-4,1.88e-3,2.45e-3,4.0,.481,.20),30:(3.04e-4,6.70e-4,3.89e-4,1.35e-3,1.74e-3,5.5,.487,.25),40:(1.69e-4,3.99e-4,2.37e-4,7.97e-4,1.04e-3,8,.493,.33),
 50:(1.08e-4,2.75e-4,1.71e-4,5.49e-4,7.19e-4,8,.495,.38),100:(2.66e-5,1.11e-4,8.44e-5,2.22e-4,3.06e-4,8,.498,.51),1000:(2.63e-7,5.59e-5,5.57e-5,1.13e-4,1.68e-4,8,.499,.60)}
def need(name,c):
    global ok
    if not c: ok=False; print('FAIL',name)
for M,T in TABLE.items():
    x,ex=start(M); xs=[x]
    for j in range(8): xs.append([U(I(t)) for t in step(*xs[-1],22*2**j)])
    h=[mx(*t) for t in xs]; g=I(1)/M; gaps=[]
    for j0 in (2,3,4):
        if mpf(h[j0].b)<=1e-4: gaps.append(G_(-iv.log(2400*h[j0])/(2**j0*I('10.5')/(g*g*I('1.5')*M))/g))
    e0=G_(iv.sqrt(field(M)-losses(h,xs))); fa=factor(x); v=[F(ex['y']),F(ex['p']),F(ex['o']),F(x[0]),F(x[1])]
    print('m/g %-4d y %.3g p %.3g o %.3g u %.3g d %.3g'%((M,)+tuple(v)),'| e1 %.1g e2 %.1g v %.1g | factor %.2f, simple form %.2f | largest number at step 4: %.1e | gap/g %.3f | e_0 >= %.4f'%(F(x[2]),F(x[3]),F(x[4]),fa,factor(x,False),F(h[4]),max(gaps),e0),flush=True)
    # o is not compared: here the momentum sum is bounded by (L/2)(1+1/c)exp(-c), not by K_1, which is a little larger at m/g = 25 and 26
    need('table y, p, u, d at %d'%M,all(a<=b*1.0001 for a,b in zip([v[0],v[1],v[3],v[4]],[T[0],T[1],T[3],T[4]]))); need('e1, e2, v',F(x[2])<=3e-7 and F(x[3])<=3e-7 and F(x[4])<=6e-9)
    need('factor at %d'%M,fa>=T[5]); need('four steps to 1e-12',F(h[4])<=1e-12); need('mean field at %d'%M,e0>=T[6]); need('gap at %d'%M,max(gaps)>=T[7])
r=F(mx(*step(*[I('1e-4')]*5,2,False))/I('1e-4')**2); print('Lemma 5 (ii) at 1e-4: %.0f (2400)'%r); need('Lemma 5',r<=2400)
# Remark after Proposition 1: even rings with 1.5/g <= L <= 53/g, D_1 = 1/2, eta = 0; x = gL. Everything is largest at m/g = 25 (checked for larger values too).
w=[I(0),I(0),I(-99)]
for M in (25,30,50,100,1000):
    g=I(1)/M
    for i in range(200):
        x=I([1.5+51.5*i/200,1.5+51.5*(i+1)/200]); L=x*M; gL=g*x; s=I('1.5')-I('0.46')*gL; D2=4-I('0.63')*gL-s
        dl=(2*(I(1)/16+(I('0.25')+iv.sqrt(c1))**2)+4*(I('0.0092')+I('0.067')/L)/D2+I('1e-6'))/4          # delta/(g^4 L)
        ep=100*L*M**4*iv.exp(-ms*(L-A2)) if i else 100*I('1.5')*M**5*iv.exp(-ms*(I('1.5')*M-A2))           # eps_L/(g^4 L), decreasing in L
        low=mn((1-g*g/2-g*g*dl)*D(x),(s-gL/8)*M)-2*ep*g**3*x                                               # (E_2 - E_0)/g
        w=[mx(w[0],dl+2*ep),mx(w[1],(dl+2*ep)*g*g*x),mx(w[2],-low)]; need('s > g^2 L/8',mpf((s-gL/8).a)>0)
print('shorter even rings: (E1-E0) m^2/(g^4 L) <= %.4f, (E1-E0)/g <= %.4f, (E2-E0)/g >= %.4f'%(F(w[0]),F(w[1]),-F(w[2]))); need('shorter rings',F(w[0])<=.09 and F(w[1])<=.008 and F(w[2])<=-1.49)
print('ALL OK' if ok else 'FAILED')
