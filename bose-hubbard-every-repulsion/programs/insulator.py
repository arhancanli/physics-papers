# Control: inside the insulator the inequality of the section on higher densities must give no positive value, for any multipliers.  Floating point, own search over the multipliers.
# The state at one particle per site is described by its second-order data: E/V = -4d/U, k_2 = 4d/U^2.   usage: insulator.py d pt U1 U2 ...   (WORK as in higher.py; needs the bins of program D)
import sys,os,numpy as np
import importlib.util
sp_=importlib.util.spec_from_file_location('rc',os.path.join(os.path.dirname(os.path.abspath(__file__)),'cert_d.py'));rc=importlib.util.module_from_spec(sp_);sys.argv=[sys.argv[0]]+sys.argv[1:];sp_.loader.exec_module(rc)
rc.VT=np.array([[0,0,0,0,0],[0,0,0,0,1]]);rc.EPS=1e-7;ST=rc.ST;d=rc.d;T2=2*d;mode=sys.argv[2]
def hull(U):
    e=-T2*ST[:,1]+U*ST[:,2];H=[]
    for i in np.argsort(ST[:,0],kind='stable'):
        if H and ST[i,0]-ST[H[-1],0]<1e-4:
            if e[i]<e[H[-1]]: H[-1]=i
            else: continue
        while len(H)>2 and (ST[H[-2],0]-ST[H[-3],0])*(e[H[-1]]-e[H[-3]])<=(e[H[-2]]-e[H[-3]])*(ST[H[-1],0]-ST[H[-3],0]): H.pop(-2)
        H.append(i)
    return H,e
def pair(H,x):
    r=ST[H,0];j=int(np.searchsorted(r,x));j=min(max(j,1),len(H)-1);return H[j-1],H[j]
def en(H,e,x): a,b=pair(H,x);return e[a]+(e[b]-e[a])*(x-ST[a,0])/(ST[b,0]-ST[a,0])
def setup(rho,U,y,H,e):
    P=rc.V();P.a1,P.a2=pair(H,rho);e0=en(H,e,rho);ds=[x for x in (.03,.05,.08,.12,.18,.25,.35,.5,.8) if rho-x>0];P.db=min(ds,key=lambda x:(en(H,e,rho-x)-e0+y)/x);dc=[x for x in (.05,.1,.15,.2,.3,.45) if rho+x<ST[:,0].max()];P.dc=min(dc,key=lambda x:(en(H,e,rho+x)-e0+y)/x)
    P.b1,P.b2=pair(H,rho-P.db);P.c1,P.c2=pair(H,rho+P.dc);P.rt=rho;return P,e0
def val(P,x,c,var):
    P.c0,P.lam,P.n,P.s,P.th=x
    if var=='theta1': P.th=1.;P.n=P.s=0.
    if var=='s0': P.s=0.
    if not rc.parok(P): return -9
    rc.NOD=var in ('noD','s0','theta1')
    return rc.value(P,c,0.)
def best(rho,U,y,k,H,e,var='full',starts=None,maxit=60):
    P,e0=setup(rho,U,y,H,e);c=[(rho,rho),(U,U),(y,y),(k,k),0];G=(U*k-e0+y)/T2
    opt=[2*G,1.5*G+.5*(1-rho+k),1.5*G+.5*rho];P.hop=int(np.argmin(opt));P.ze=int(np.argmax([1-4*rho,1-4*(1-rho+k)-2*k,(1-2*rho)**2-4*G*G-9*k,-1]));B=(-9,None);sc=max(1,U/35)
    if var=='theta1': starts=[(.2,.5,0,0,1.),(.5,.3,0,0,1.),(.05,.9,0,0,1.)]
    for x0 in starts or [(.05,.9,1.3*sc,-.05,.3),(.4,.2,2.1*sc,-.25,.06),(.1,.6,3*sc,-.4,.6),(.3,.3,1.5*sc,-.1,.0)]:
        x=list(x0);st=[.12,.12,.4*sc,.12,.12];v=val(P,x,c,var)
        for it in range(maxit):
            im=False
            for j in range(5):
                if var=='theta1' and j>1: continue
                for sg in (-1,1):
                    z=list(x);z[j]+=sg*st[j]
                    if j==4: z[4]=min(.985,max(0,z[4]))
                    w=val(P,z,c,var)
                    if w>v+1e-7: v,x,im=w,z,True;break
            if not im:
                st=[a/2 for a in st]
                if st[0]<.008: break
        if v>B[0]: B=(v,x)
    return B[0]/rho,B[1],G
def worst(rho,U,var,H,e,stop=None):
    e0=en(H,e,rho);kM=min(.4,(T2*rho+e0)/U);w=(9,);x=None
    for i in range(7):
        for j in range(4):
            k=kM*(i/6)**2.2;yM=T2*rho+e0-U*k
            if yM<0: continue
            y=yM*[0,.004,.03,.15][j];G=(U*k+y-e0)/T2
            if G>min(rho,1-rho+3*k+2*np.sqrt(2*k*rho)): continue
            b=best(rho,U,y,k,H,e,var,[tuple(x)] if x else None,14 if x else 60)
            if x is not None and b[0]<w[0]: b2=best(rho,U,y,k,H,e,var);b=b2 if b2[0]>b[0] else b
            if b[0]<w[0]: w=(b[0],y,k,b[2]);x=b[1]
            if stop is not None and w[0]<stop: return w
    return w
if __name__=='__main__':
    if mode=='pt':  # density one, second order data of the insulator: E/V=-2 d*2/U, k2=4d/U^2, G=4/U : the value must be negative
        for U in [float(a) for a in sys.argv[3:]]:
            H,e=hull(U);e0=en(H,e,1.);E=-4*d/U;y=e0-E;k=4*d/U**2;b=best(1.,U,max(y,0),k,H,e);print('d',d,'U',U,'trial energy %.5f second order %.5f y %.5f k2 %.5f G %.4f'%(e0,E,y,k,b[2]),'best value %.5f'%b[0],np.round(b[1],3),flush=True)
    if mode=='worst':
        rho=float(sys.argv[3]);var=sys.argv[4]
        for U in [float(a) for a in sys.argv[5:]]:
            H,e=hull(U);w=worst(rho,U,var,H,e,-1e-3);print('d',d,'rho',rho,'U',U,var,'worst best-value/rho %.5f at y %.4f k2 %.5f G %.4f'%w,flush=True)
