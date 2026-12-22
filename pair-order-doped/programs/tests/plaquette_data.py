# Test: one plaquette (all charges 0..8), second-order couplings of two plaquettes, alpha_*, two blocks by brute force, wrong contact geometry, rigorous-size bound for (P3).
import numpy as np, itertools, json
def jw(n):
    ops=[]
    for j in range(n):
        M=np.zeros((1<<n,)*2)
        for s in range(1<<n):
            if s>>j&1:M[s^(1<<j),s]=(-1)**bin(s&((1<<j)-1)).count('1')
        ops.append(M)
    return ops
C=jw(8);par=np.diag([(-1.)**bin(s).count('1') for s in range(256)]);Ne=np.array([bin(s).count('1') for s in range(256)])
up=lambda i:C[i];dn=lambda i:C[4+i]
hop=sum(o(i).T@o((i+1)%4)+o((i+1)%4).T@o(i) for o in (up,dn) for i in range(4));dbl=sum(up(i).T@up(i)@dn(i).T@dn(i) for i in range(4))
nu=np.array([bin(s&15).count('1') for s in range(256)])
def solve(U):
    h=-hop+U*dbl;E={};ev=np.zeros(256);Q=np.zeros((256,256));k0=0;lab=[]
    for n in range(9):
        for a in range(max(0,n-4),min(4,n)+1):
            i=np.nonzero((Ne==n)&(nu==a))[0];w,v=np.linalg.eigh(h[np.ix_(i,i)]);Q[np.ix_(i,range(k0,k0+len(i)))]=v;ev[k0:k0+len(i)]=w;lab+=[(n,a)]*len(i);k0+=len(i)
            E[n]=min(E.get(n,9e9),w[0])
    lab=np.array(lab);mu=(E[4]-E[2])/2;k=ev-mu*lab[:,0]-(E[4]-4*mu)
    return h,E,mu,k,Q,lab
def coupl(k,Q,lab,bonds):
    z=np.argsort(k)[:2];z=sorted(z,key=lambda j:lab[j,0]);v2,v4=Q[:,z[0]],Q[:,z[1]]
    def T(a,b):                                   # contact applied to a(R) x b(R'), hopping -1; R before R' in the ordering
        M=np.zeros((256,256))
        for i,j,t in bonds:
            for o in (up,dn):M+=-t*(np.outer(o(i).T@par@a,o(j)@b)+np.outer(par@o(i)@a,o(j).T@b))
        return Q.T@M@Q
    st={'44':(v4,v4),'22':(v2,v2),'24':(v2,v4),'42':(v4,v2)};TT={s:T(*x) for s,x in st.items()}
    K=k[:,None]+k[None,:];z=K<1e-9
    leak=max(abs(M[z]).max() for M in TT.values());R=1/np.where(z,np.inf,K)
    f=lambda a,b:-(TT[a]*R*TT[b]).sum()
    return f('44','44'),f('22','22'),f('24','24'),f('42','42'),f('24','42'),v2,v4,leak,TT,K
def row(u,V,X):                                   # brute force: row of three
    out=[]
    for m in range(4):
        S=list(itertools.combinations(range(3),m));H=np.zeros((len(S),)*2)
        for i,s in enumerate(S):
            n=[x in s for x in range(3)]
            for a,b_ in ((0,1),(1,2)):
                H[i,i]+=u*(n[a]+n[b_])+V*(n[a]*n[b_])
                if n[a]!=n[b_]:s2=tuple(sorted(set(s)^{a,b_}));H[S.index(s2),i]+=X
        w,v=np.linalg.eigh(H);out.append((S,w,v[:,0]*np.sign(v[:,0].sum())))
    return out
def twoblock(e44,e22,e24,X,al,eps):               # six plaquettes, 64 states; levels of N=0,1,2 extra pairs, inner scale 1, outer eps
    con=[(0,1,1.),(1,2,1.),(3,4,1.),(4,5,1.),(0,3,eps),(1,3,eps*al**2),(0,4,eps*al**2)];o=[]
    for m in (2,3,4):
        S=[s for s in range(64) if bin(s).count('1')==m];p={s:i for i,s in enumerate(S)};H=np.zeros((len(S),)*2)
        for a,b_,w in con:
            for i,s in enumerate(S):
                x,y=s>>a&1,s>>b_&1;H[i,i]+=w*(e22 if x&y else e24 if x|y else e44)
                if x!=y:H[p[s^(1<<a)^(1<<b_)],i]+=w*X
        o.append(np.linalg.eigvalsh(H))
    return o
res={}
if __name__=="__main__":
  for U in (1.,2.,3.,4.):
    h,E,mu,k,Q,lab=solve(U);e=sorted(k);
    gs={n:round(min(k[lab[:,0]==n]),5) for n in range(9)}
    e44,e22,e24,e42,X,v2,v4,leak,TT,K=coupl(k,Q,lab,[(1,0,1.),(2,3,1.)])
    print(f"\nU={U}: lowest k by electron number {gs}\n  kernel {np.round(e[:3],12)} gap g={e[2]:.5f}  first excited inside N=4: {sorted(k[lab[:,0]==4])[1]:.4f}  (P T P max {leak:.1e})")
    sg={(0,1):1,(2,3):1,(1,2):-1,(3,0):-1};D=sum(s*(up(i)@dn(j)+up(j)@dn(i)) for (i,j),s in sg.items());w=v2@D@v4
    u=e24-e44;V=e44+e22-2*e24;R=row(u,V,X);cv=[R[0][1][0]+R[2][1][0]-2*R[1][1][0],R[1][1][0]+R[3][1][0]-2*R[2][1][0]]
    n=lambda m:np.array([sum(a*a for s,a in zip(R[m][0],R[m][2]) if x in s) for x in range(3)]);d=n(2)-n(1)
    r=[sum(R[2][2][i]*R[1][2][R[1][0].index(tuple(sorted(set(s)-{x})))] for i,s in enumerate(R[2][0]) if x in s) for x in range(3)]
    al=(d[0]/(2*abs(d[1])))**.5;J=-X*(r[0]**2+2*al**2*r[0]*r[1]);c=abs(w)*sum(r)
    print(f"  e44={e44:.4f} e22={e22:.4f} e24={e24:.4f} e42={e42:.4f} X={X:.4f} | (P3) margins e44-e24={e44-e24:.3f}, e22-e24={e22-e24:.3f} | w={w:.4f}\n  convexity {cv[0]:.3f} {cv[1]:.3f}  delta_mid={d[1]:.5f} delta_end={d[0]:.5f} r_end={r[0]:.4f} r_mid={r[1]:.4f}  alpha*={al:.5f}  J'={J:.4f}  c={c:.4f}  V_0/2|X|={V/2/abs(X):.4f}")
    # two blocks, exact six-plaquette pair clusters, linear in the outer strength
    ep=1e-6;b0=twoblock(e44,e22,e24,X,0,0.)
    for a in (0.,.5*al,.9*al,al,1.1*al,2*al):
        o=twoblock(e44,e22,e24,X,a,ep);d2=(o[0][0]-b0[0][0])/ep;d3=(o[1][:2]-b0[1][:2])/ep;d4=(o[2][0]-b0[2][0])/ep
        print(f"    alpha/alpha*={a/al:.1f}: V'={d2+d4-d3.sum():+9.4f}  J'={(d3[1]-d3[0])/2:8.4f}")
    # crude bound: |e22| <= |T 22|^2/min k over the charges reached; variational upper bound for e24
    M=TT['22'];n1=lab[:,0];ch=sorted({(int(n1[i]),int(n1[j])) for i,j in zip(*np.nonzero(abs(M)>1e-9))});dmin=min(min(k[n1==a])+min(k[n1==b_]) for a,b_ in ch)
    A=np.round(TT['24']/np.where(K<1e-9,1,K),3)*(K>1e-9);var=(A*TT['24']).sum()**2/(A*A*K).sum()
    print(f"  (P3) without inverting: e22 >= -|T|22>|^2/min(k+k') = -{(M**2).sum():.4f}/{dmin:.4f} = {-(M**2).sum()/dmin:.4f} (charges {ch});  e24 <= {-var:.4f} (trial vector)")
    bad=coupl(k,Q,lab,[(1,0,1.),(2,1,1.)]);print(f"  WRONG VARIANT contact (1-0, 2-1'), edge of opposite d-wave sign on R': X={bad[4]:+.4f}, e24={bad[2]:.4f}, e42={bad[3]:.4f}")
    res[U]=dict(e=[e44,e22,e24,X],al=al,J=J,c=c)
  json.dump(res,open('ref1_plaq.json','w'))
