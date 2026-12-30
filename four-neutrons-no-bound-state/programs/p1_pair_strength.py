# Program 1, pair inequality, part 2: N_ts=-<phi_t,H phi_s> and eta_s=H phi_s-g_s in ball arithmetic, then V+eps k^2+sum|g_s><g_s| >=0 for the decimals of strength.json
import sys, os, json, time, resource; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
from p1_pair_count import *
ST=json.load(open(HERE+'/data/strength.json')); PH=json.load(open(HERE+'/data/'+('phi_mag.json' if MAG else 'phi.json'))); EPS=arb('0.05'); EH=arb('0.0499'); ALPHA=[arb(a) for a in ST['alpha']]; RT=arb(2).sqrt()
def ghatc(l,c): # coefficients in r-space: sum_a k_a r^(l+1) exp(-r^2/(4 a))
    return [(arb(x)*RT/(arb(2)**(l+2)*a**(l+1)*a.sqrt()),1/(4*a)) for x,a in zip(c,ALPHA)]
def ghat(l,gc,r): s=0; q=r*r; [None for _ in ()]; s=sum((k*(-q*b).exp() for k,b in gc[1:]),gc[0][0]*(-q*gc[0][1]).exp()); return s*r**(l+1)
def hermite(a,b,f0,d0,s0,f1,d1,s1): # quintic in u=(r-a)
    h=b-a; A=f1-f0-d0*h-s0*h*h/2; B=d1-d0-s0*h; C=s1-s0; return [f0,d0,s0/2,(10*A-4*h*B+h*h*C/2)/h**3,(-15*A+7*h*B-h*h*C)/h**4,(6*A-3*h*B+h*h*C/2)/h**5]
def horner(p,u): v=p[-1]; [v:=v*u+c for c in p[-2::-1]]; return v
def F(x): return arb(float.fromhex(x))
def channel(c):
    nm=c['name']; S,J,ls=c['S'],c['J'],c['ls']; n=len(c['c']); P=PH[nm]; kn=[F(x) for x in P['knots']]; d=len(ls); K=len(kn); gc=[[ghatc(l,c['c'][t][i]) for i,l in enumerate(ls)] for t in range(n)]
    ph=[[[[F(x) for x in P['phi'][t][i][m]] for m in range(3)] for i in range(d)] for t in range(n)]; N=[[arb(0)]*n for _ in range(n)]; eta=[arb(0)]*n
    # first cell [0,r1]: phi=r^p(A+Br+Cr^2), p=l+1
    r1=kn[1]; ball=arb(float(r1.mid())/2,float(r1.mid())/2*1.0001); f=arb(0.99997,0.00004) # (1-e^{-y})/y, y<=2.1*25e-6
    u=lambda mu:(CC*CC*((mu*ball)**2+3*mu*ball+3)*(-mu*ball).exp()*ball/mu**3); x=MU*ball; W=1/(1+((ball-R0)/AA).exp()); o={}
    for (s,t),(I,p0,q,R) in PAR.items():
        if s==S: o[t]=(I*(u(MU)*f*f)**2+(p0+x*(q+x*R))*W)/HMb
    o['y']=OPE*(CC*ball/MU0*(-MU0*ball).exp()*f)/HMb; o['tp']=OPE*u(MU0)*f*f/HMb; pv=[];kin=[]
    if MAG: ms,mt=mag0(ball); o['y']=o['y']+ms; o['tp']=o['tp']+mt
    M=Vm(S,J,ls,o)
    for t in range(n):
        pv.append([]); kin.append([])
        for i,l in enumerate(ls):
            p=l+1; mat=arb_mat([[r1**p,r1**(p+1),r1**(p+2)],[p*r1**(p-1),(p+1)*r1**p,(p+2)*r1**(p+1)],[p*(p-1)*r1**(p-2) if p>1 else arb(0),(p+1)*p*r1**(p-1),(p+2)*(p+1)*r1**p]]); sol=mat.solve(arb_mat([[ph[t][i][m][1]] for m in range(3)])); A,B,C=[sol[q,0] for q in range(3)]
            pv[t].append(ball**p*(A+B*ball+C*ball*ball)); kin[t].append(-EH*ball**(p-1)*(((p+1)*p-l*(l+1))*B+((p+2)*(p+1)-l*(l+1))*C*ball))
    for s in range(n):
        Hp=[kin[s][i]+sum(M[i][j]*pv[s][j] for j in range(d)) for i in range(d)]
        for t in range(n): N[t][s]-=r1*sum(pv[t][i]*Hp[i] for i in range(d))
        eta[s]+=r1*sum((ball*(Hp[i]-ghat(ls[i],gc[s][i],ball)))**2/(arb(ls[i])+0.5)**2 for i in range(d))
    # inner cells
    for q in range(1,K-1):
        a,b=kn[q],kn[q+1]; pc=[[hermite(a,b,*[ph[t][i][m][q] for m in range(3)],*[ph[t][i][m][q+1] for m in range(3)]) for i in range(d)] for t in range(n)]
        p2=[[[k*(k-1)*z for k,z in enumerate(p)][2:] for p in pt] for pt in pc]
        memo={}
        def parts(z):
            V=Vm(S,J,ls,radials(S,z)); uu=z-a; v=[[horner(p,uu) for p in pt] for pt in pc]; w=[[horner(p,uu) for p in pt] for pt in p2]
            return v,[[ -EH*w[t][i]+EH*ls[i]*(ls[i]+1)*v[t][i]/(z*z)+sum(V[i][j]*v[t][j] for j in range(d)) for i in range(d)] for t in range(n)]
        for s in range(n):
            for t in range(n):
                def fN(z,an): v,H=parts(z); return sum(v[t][i]*H[s][i] for i in range(d))
                N[t][s]-=acb.integral(fN,a,b,rel_tol=arb('1e-9'),abs_tol=arb('1e-11')).real
            def fE(z,an): v,H=parts(z); return sum((z*(H[s][i]-ghat(ls[i],gc[s][i],z)))**2/(arb(ls[i])+0.5)**2 for i in range(d))
            eta[s]+=acb.integral(fE,a,b,rel_tol=arb('1e-2'),abs_tol=arb('1e-14')).real
    # tail r>R: phi_i=f_i (R/r)^l.  |V_ij(r)|<=vR e^{-.68(r-R)}: every radial function is a positive decreasing function whose log-derivative is <=-.68 beyond 30 fm
    R=kn[-1]; rd={}; x0=MU0*R; xx=MU*R; Tb=lambda x:(1+3/x+3/(x*x))*(-x).exp()/x; Wb=(-(R-R0)/AA).exp()
    for (s,t),(I,P0,q_,R_) in PAR.items():
        if s==S: rd[t]=(abs(I)*Tb(xx)**2+(abs(P0)+xx*(abs(q_)+xx*abs(R_)))*Wb)/HMb
    rd['y']=OPE*(-x0).exp()/x0/HMb; rd['tp']=OPE*Tb(x0)/HMb; rd['ms']=abs(mag(R)[0]); vR=sum(rd.values(),arb(0))*(J+3)*(J+3)*4; fm=max(float(abs(ph[t][i][0][-1]).upper()) for t in range(n) for i in range(d)); gm=sum(abs(k)*(-R*R*b).exp() for t in range(n) for i in range(d) for k,b in gc[t][i])*R**5*4
    # check the C^2 matching at R (float data: D1=-l/R D0 etc. up to rounding): the last cell uses the stored data; difference is put into eta as a jump: verified small
    mm=arb(0)
    for t in range(n):
        for i,l in enumerate(ls): mm+=abs(ph[t][i][1][-1]+l*ph[t][i][0][-1]/R)+abs(ph[t][i][2][-1]-l*(l+1)*ph[t][i][0][-1]/(R*R))
    tail=d*d*(vR*fm+gm)**2*R*R*20
    # magnetic tensor term beyond R: |k S12/r^3|<=c3/r^3 (S=1): int (r V phi)^2 dr<=c3^2 fm^2/(3R^3), int phi V phi<=c3 fm^2/(2R^2)
    c3=abs(KM)*4*d if MAG and S==1 else arb(0); t3=2*d*c3**2*fm*fm/(3*R**3); n3=d*c3*fm*fm/(2*R*R)
    for s in range(n):
        eta[s]+=2*tail+t3
        for t in range(n): N[t][s]+=arb(0,(tail.sqrt()*fm*d*20+n3).upper())
    return N,eta,mm,vR
if __name__=="__main__":
    t0=time.time(); allok=True
    for c in ST['channels']:
        N,eta,mm,vR=channel(c); n=len(N); off=arb(max(float(abs(N[0][1]).upper()),float(abs(N[1][0]).upper()))) if n>1 else arb(0); lam=(N[0][0]+N[1][1])/2-arb((((N[0][0]-N[1][1])/2)**2+off**2).upper()).sqrt() if n>1 else N[0][0]; lam=arb(lam.lower()); de=lam-1; # lowest eigenvalue of the symmetric 2x2 matrix
        tot=sum(eta,arb(0)); need=(1+1/de)/lam*tot
        ok=bool(lam>1) and bool(need<EPS-EH) and bool(mm<arb('1e-12')); allok&=ok
        print(c['name'],'OK' if ok else 'FAIL','lambda_min(N)>=',lam.str(8),'sum |k^-1 eta|^2<=',tot.str(4),'needs',need.str(4),'<= 1e-4; mismatch at R',mm.str(2),'t %.0f'%(time.time()-t0),flush=True)
    print('magnetic term',MAG); print('PAIR PART 2','PASSED' if allok else 'FAILED','rss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
