# Program 2, pair inequality, part 2: N_ts=-<phi_t,H phi_s> by the midpoint rule with enclosed second derivative, eta_s=H phi_s-g_s by second order boxes (mpmath intervals, own formulas, two-point Taylor basis)
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from p2_pair_count import *
iv.prec=80; ST=json.load(open(HERE+'/data/strength.json')); PH=json.load(open(HERE+'/data/'+('phi_mag.json' if MAG else 'phi.json'))); EH=dec('0.0499')
F=lambda x:I(float.fromhex(x)); HB=[[1,0,0,-10,15,-6],[0,1,0,-6,8,-3],[0,0,.5,-1.5,1.5,-.5],[0,0,0,10,-15,6],[0,0,0,-4,7,-3],[0,0,0,.5,-1,.5]]
def pol(c,x): v=I(0); [v:=v*x+z for z in c[::-1]]; return v
def der(c): return [k*z for k,z in enumerate(c)][1:]
def main(sub):
    al=True; t0=time.time(); A=[dec(a) for a in ST['alpha']]
    for c in [z for z in ST['channels'] if len(sys.argv)<3 or z['name'] in sys.argv[2].split(',')]:
        nm,S,J,ls=c['name'],c['S'],c['J'],c['ls']; n=len(c['c']); d=len(ls); P_=PH[nm]; kn=[float.fromhex(x) for x in P_['knots']]; K=len(kn); ph=[[[[F(x) for x in P_['phi'][t][i][m]] for m in range(3)] for i in range(d)] for t in range(n)]
        gc=[[[(dec(x)*iv.sqrt(I(2))/(I(2)**(l+2)*a**(l+1)*iv.sqrt(a)),1/(4*a)) for x,a in zip(c['c'][t][i],A)] for i,l in enumerate(ls)] for t in range(n)]
        N=[[I(0)]*n for _ in range(n)]; et=[I(0)]*n
        # first cell (0,r1]: phi=r^(l+1)(a0+a1 s+a2 s^2), s=r/r1, crude bounds
        r1=I(kn[1]); r=I([0,kn[1]]); s_=I([0,1]); z=lambda t:s_*t; y0=z(dec('2.1')*r1/m0)*fope; tT=lambda m:z(dec('2.1')**2*r1*(m*m*r1*r1+3*m*r1+3)/m**3); t_0=tT(m0)*fope; tt=tT(mb)**2; w=1/(1+iv.exp((r-dec('0.5'))*5)); vm=(3*y0+13*t_0+sum((abs(P[k][0])*tt+(abs(P[k][1])+abs(P[k][2])*r1+abs(P[k][3])*r1*r1)*w)*(J+3)**2*3 for k in P if k[1]==str(S)))/h2m; q3=lambda k:abs(P[k][0])*tt+(abs(P[k][1])+abs(P[k][2])*r1*mb+abs(P[k][3])*(r1*mb)**2)*w; vm=(3*y0+q3('c0')+ls[0]*(ls[0]+1)*q3('l0'))/h2m if S==0 else vm; vm=vm+abs(km)*bm**3*(3*(I(1)/16+bm*r1/16+(bm*r1)**2/48)*2/3+4*(bm*r1)**2/720) if MAG else vm; vb=I(up(vm)); hp=[[None]*d for _ in range(n)]; pv=[[None]*d for _ in range(n)]
        for t in range(n):
            for i,l in enumerate(ls):
                f0,f1,f2=ph[t][i][0][1]/r1**(l+1),ph[t][i][1][1]/r1**l,ph[t][i][2][1]*(r1**(1-l)); p=l+1 # f0=a0+a1+a2, f1=p a0+(p+1)a1+(p+2)a2, f2=p(p-1)a0+(p+1)p a1+(p+2)(p+1)a2
                b1=f1-p*f0; b2=f2-p*(p-1)*f0; a2=(b2-2*p*b1)/2; a1=b1-2*a2; a0=f0-a1-a2 # b1=a1+2a2, b2=2p a1+(4p+2)a2
                pv[t][i]=r**p*(a0+a1*s_+a2*s_*s_); hp[t][i]=-EH*r**(p-1)/r1*(2*p*a1+(4*p+2)*a2*s_)
        for t in range(n):
            Ht=[hp[t][i]+I([-1,1])*vb*sum(abs(pv[t][j]) for j in range(d)) for i in range(d)]
            for q in range(n): N[q][t]-=r1*sum(pv[q][i]*Ht[i] for i in range(d))
            et[t]+=r1*sum((r*(Ht[i]-r**(ls[i]+1)*sum(k*iv.exp(-r*r*bb) for k,bb in gc[t][i])))**2/(I(ls[i])+I(1)/2)**2 for i in range(d))
        for q in range(1,K-1):
            a,b=kn[q],kn[q+1]; H=I(b)-I(a); pc=[]
            for t in range(n):
                pc.append([])
                for i in range(d):
                    dat=[ph[t][i][0][q],ph[t][i][1][q]*H,ph[t][i][2][q]*H*H,ph[t][i][0][q+1],ph[t][i][1][q+1]*H,ph[t][i][2][q+1]*H*H]; c0=[sum(dat[u]*HB[u][k] for u in range(6)) for k in range(6)]; D=[c0]; [D.append(der(D[-1])) for _ in range(4)]; pc[-1].append(D)
            for m in range(sub):
                s0,s1=I(m)/sub,I(m+1)/sub; sc=(s0+s1)/2; res=[]
                for (tt_,rr) in ((sc,I(a)+H*sc),(I([s0.a,s1.b]),I(a)+H*I([s0.a,s1.b]))):
                    R=J2(rr,I(1),I(0)); V=pot(S,J,ls,R); ri=inv(R); r2=ri*ri; f=[[J2(pol(pc[t][i][0],tt_),pol(pc[t][i][1],tt_)/H,pol(pc[t][i][2],tt_)/H**2) for i in range(d)] for t in range(n)]; g=[[J2(pol(pc[t][i][2],tt_)/H**2,pol(pc[t][i][3],tt_)/H**3,pol(pc[t][i][4],tt_)/H**4) for i in range(d)] for t in range(n)]
                    Hp=[[g[t][i]*(-EH)+f[t][i]*r2*(EH*ls[i]*(ls[i]+1))+sum((V[i][j]*f[t][j] for j in range(1,d)),V[i][0]*f[t][0]) for i in range(d)] for t in range(n)]
                    e=[]
                    for t in range(n):
                        e.append([])
                        for i,l in enumerate(ls):
                            G=None
                            for k,bb in gc[t][i]: x=ex(-(R*R)*bb)*k; G=x if G is None else G+x
                            for _ in range(l+1): G=G*R
                            e[-1].append(R*(Hp[t][i]-G))
                    NN=[[sum((f[u][i]*Hp[t][i] for i in range(1,d)),f[u][0]*Hp[t][0]) for t in range(n)] for u in range(n)]; res.append((e,NN))
                w=H/sub; hh=I([-1,1])*w/2; h2=I([0,1])*w*w/8
                for t in range(n):
                    for u in range(n): N[u][t]-=w*res[0][1][u][t].v+w**3/24*res[1][1][u][t].e
                    et[t]+=w*sum((res[0][0][t][i].v+res[0][0][t][i].d*hh+res[1][0][t][i].e*h2)**2/(I(ls[i])+I(1)/2)**2 for i in range(d))
        tail=dec('1e-9') # beyond 30 fm: |V|<=1e-8 e^{-.6(r-30)}, |phi|<=4, g<1e-20: the integrals are below 1e-10
        of=max(up(abs(N[0][1])),up(abs(N[1][0]))) if n>1 else 0.; lam=lo((N[0][0]+N[1][1])/2-iv.sqrt(I(up(((N[0][0]-N[1][1])/2)**2+I(of)**2)))) if n>1 else lo(N[0][0]); lam=lam-1e-8-(1e-5 if MAG else 0); tot=sum(up(x) for x in et)+1e-9; need=(1+1/(lam-1))/lam*tot if lam>1 else 9e9; ok=lam>1 and need<1e-4; al&=ok
        print(nm,'lambda_min(N)>=%.7f'%lam,'sum|k^-1 eta|^2<=%.2e'%tot,'needs %.2e <= 1e-4'%need,'OK' if ok else 'FAIL','max phi(30) %.3f'%max(float(abs(ph[t][i][0][-1]).b) for t in range(n) for i in range(d)),'t %.0f'%(time.time()-t0),flush=True)
    print('magnetic term',MAG,'(beyond 30 fm: |k S12/r^3|<=.0118/r^3 for S=1: N changes by less than 1e-5, which is subtracted; bound of the change:)','%.1e'%(.0118*2*max(1e-9,max(float(abs(F(P_['phi'][t][i][0][-1])).b) for c in ST['channels'] if c['S']==1 for P_ in [PH[c['name']]] for t in range(len(c['c'])) for i in range(len(c['ls']))))**2/1800*2)); print('SECOND PROGRAM, STRENGTH','PASSED' if al else 'FAILED')
if __name__=="__main__": main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
