# Numerical renormalisation, program two: written separately from program one; blocks of particle number and total S^z, numerical quadrature
# for the bath, 200 states kept, energy grid of ratio 4. Floating point, truncated: an illustration, no part of any proof.
# Same quantities as in blocks_one.py: r = ||P S^z P||/lambda, lambda = 2 t_N, and m(b)/b; controls J = 0 and J = -1.
# usage: python3 -I blocks_two.py [states kept = 200] [ratio of the energy grid = 4]
import math, resource, sys
import numpy as np
KEEP=int(sys.argv[1]) if len(sys.argv)>1 else 200
LAM=float(sys.argv[2]) if len(sys.argv)>2 else 4.
LIMIT=95                                        # MB; the program stops itself above
def memory():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return m/1e6 if sys.platform=='darwin' else m/1e3
def chain(kind,NS):
    x,w=np.polynomial.legendre.leggauss(80); th=lambda E:math.asin(E/2)
    ed=[2*LAM**(-k) for k in range(32)]+[0.]; E=[];W=[]
    for hi,lo in zip(ed[:-1],ed[1:]):
        a,b=th(lo),th(hi); t=.5*(b-a)*x+.5*(a+b); e=2*np.sin(t)          # E=2 sin t: rho dE = (2/pi)cos^2 t dt or dt/pi
        r=(2/np.pi*np.cos(t)**2 if kind=='half' else np.ones_like(t)/np.pi)*w*.5*(b-a)
        E.append((r*e).sum()/r.sum()); W.append(r.sum())
    E=np.array(E+[-e for e in E]);W=np.array(W+W); assert abs(W.sum()-1)<1e-9
    v=np.sqrt(W);Q=[v];T=[]
    for n in range(NS):
        y=E*Q[-1]
        for _ in range(3):
            for q in Q: y=y-q*(q@y)
        T.append(np.linalg.norm(y));Q.append(y/T[-1])
    return T
SITE=[(0,0),(1,1),(1,-1),(2,0)]                      # 0,u,d,ud
CU={(0,1):1.,(2,3):1.}; CD={(0,2):1.,(1,3):-1.}      # c|s> -> (s',s)
def run(J,T,b=0.):
    # start: impurity (2Sz=+-1) x site 0
    st=[(m,s) for m in(1,-1) for s in range(4)]; H=np.zeros((8,8));Z=np.zeros((8,8));F=[np.zeros((8,8)) for _ in range(2)]
    for i,(m,s) in enumerate(st):
        sz=SITE[s][1]/2; H[i,i]=J*m/2*sz-b*m/2; Z[i,i]=m/2
        for j,(m2,s2) in enumerate(st):
            if m2==1 and m==-1 and s==1 and s2==2: H[j,i]+=J/2; H[i,j]+=J/2     # S+ s-
            if m2==m:
                F[0][j,i]=CU.get((s2,s),0.);F[1][j,i]=CD.get((s2,s),0.)
    qn=[(SITE[s][0],m+SITE[s][1]) for m,s in st]
    idx={q:[i for i in range(8) if qn[i]==q] for q in set(qn)}
    Hb={q:H[np.ix_(i,i)] for q,i in idx.items()}; Zb={q:Z[np.ix_(i,i)] for q,i in idx.items()}
    fb=[{} for _ in range(2)]
    for q,i in idx.items():
        for k,d in((0,1),(1,-1)):
            q2=(q[0]-1,q[1]-d)
            if q2 in idx: fb[k][q]=F[k][np.ix_(idx[q2],i)]      # f: block q -> q2
    out=[]
    for n,t in enumerate(T):
        ev={};U={}
        for q,h in Hb.items(): ev[q],U[q]=np.linalg.eigh(h)
        al=np.sort(np.concatenate(list(ev.values())));e0=al[0];cut=np.inf
        if len(al)>KEEP:
            k=KEEP
            while k<len(al)-1 and al[k]-al[k-1]<1e-3*t:k+=1
            cut=.5*(al[k]+al[k-1])
        for q in list(ev):
            m=ev[q]<cut
            if not m.any(): del ev[q],U[q];continue
            ev[q]=ev[q][m]-e0;U[q]=U[q][:,m]
        Zb={q:U[q].T@Zb[q]@U[q] for q in ev}
        nf=[{},{}]
        for k,d in((0,1),(1,-1)):
            for q,M in fb[k].items():
                q2=(q[0]-1,q[1]-d)
                if q in U and q2 in U: nf[k][q]=U[q2].T@M@U[q]
        a=0.;gs=[]
        for q in ev:
            m=ev[q]<=2*t
            if m.any(): a=max(a,np.linalg.norm(Zb[q][np.ix_(m,m)],2))
            gs+=[Zb[q][i,i] for i in range(len(ev[q])) if ev[q][i]<1e-7*t]
        out.append((t,a,float(np.mean(gs)),max(gs)))
        # add a site
        comp={}
        for q in ev:
            for s,(c,z) in enumerate(SITE): comp.setdefault((q[0]+c,q[1]+z),[]).append((q,s))
        off={}
        Hn={};Zn={};fn=[{},{}]
        for Qn,l in comp.items():
            p=0;o={}
            for q,s in l: o[(q,s)]=p;p+=len(ev[q])
            off[Qn]=o;h=np.zeros((p,p));zz=np.zeros((p,p))
            for q,s in l:
                r=slice(o[(q,s)],o[(q,s)]+len(ev[q]));h[r,r]+=np.diag(ev[q]);zz[r,r]=Zb[q]
            for q,s in l:                                   # t f_old^+ c_new + h.c.
                for k,d,C in((0,1,CU),(1,-1,CD)):
                    for (s2,s1),val in C.items():
                        if s1!=s: continue
                        q2=(q[0]+1,q[1]+d)
                        if (q2,s2) in o and q2 in nf[k]:
                            M=nf[k][q2].T*(-1)**q[0]*val*t   # old q -> q2 by f^+
                            r2=slice(o[(q2,s2)],o[(q2,s2)]+len(ev[q2]));r=slice(o[(q,s)],o[(q,s)]+len(ev[q]))
                            h[r2,r]+=M;h[r,r2]+=M.T
            Hn[Qn]=h;Zn[Qn]=zz
        for Qn,l in comp.items():
            for k,d,C in((0,1,CU),(1,-1,CD)):
                Q2=(Qn[0]-1,Qn[1]-d)
                if Q2 not in comp: continue
                M=np.zeros((len(Hn[Q2]),len(Hn[Qn])))
                for q,s in l:
                    for (s2,s1),val in C.items():
                        if s1==s:
                            r=off[Qn][(q,s)];r2=off[Q2][(q,s2)];L=len(ev[q])
                            M[r2:r2+L,r:r+L]=np.eye(L)*(-1)**q[0]*val
                fn[k][Qn]=M
        Hb,Zb,fb=Hn,Zn,fn
        if memory()>LIMIT: print('STOP memory');print('RESULT FAIL');sys.exit(1)
    return out
ok=True; NS=26
for kind,JS in(('half',(3.,2.,1.4,1.,.7)),('line',(3.,2.,1.4))):
    T=chain(kind,NS); ok&=abs(T[-1]/T[-2]*LAM**.5-1)<1e-3
    for J in JS:
        r=[x[1]/(2*x[0]) for x in run(J,T)][-4:]; ok&=abs(r[3]/r[1]-1)<.02 and abs(r[2]/r[0]-1)<.02
        print("BLOCK %s J %.2f r %.4g (last four steps %s)"%(kind,J,max(r[2:])," ".join("%.4g"%x for x in r)),flush=True)
    for J in(0.,-1.):
        o=run(J,T); ok&=o[-1][1]>.4
        print("CONTROL %s J %.2f norm at steps 5, 11, 18, 25: %s"%(kind,J," ".join("%.4f"%o[i][1] for i in(5,11,18,25))),flush=True)
T=chain('half',NS)
for J in(2.,1.,.7,-1.):
    m=[run(J,T,b)[-1][2]/b for b in(1e-2,1e-3,1e-4)]
    print("FIELD half J %.2f m(b)/b for b = 1e-2, 1e-3, 1e-4: %s"%(J," ".join("%.4g"%x for x in m)),flush=True)
    ok&=(m[2]<1.1*m[1]) if J>0 else m[2]>4000
print("memory MB %.0f"%memory());print("RESULT","OK" if ok else "FAIL");sys.exit(0 if ok else 1)
