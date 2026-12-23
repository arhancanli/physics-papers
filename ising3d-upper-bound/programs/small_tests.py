# Exact small-volume tests of the kinds of constraints (numerical linear algebra, not part of the proof). (1) reflection matrices in free boxes, (2) infrared inequality at every momentum of the 4x4x4 torus (exact transfer matrix), (3) zero mode
import numpy as np,itertools,time
t0=time.time()
def law(sites,K):
    n=len(sites);ix={v:i for i,v in enumerate(sites)};s=np.arange(1<<n,dtype=np.int64);H=np.zeros(1<<n,np.int16);nb=0
    for v,i in ix.items():
        for d in range(3):
            w=list(v);w[d]+=1;j=ix.get(tuple(w))
            if j is not None:H+=(1-2*((s>>i^s>>j)&1)).astype(np.int16);nb+=1
    p=np.exp(K*H);return ix,s,p/p.sum()
def rp(sites,K,theta,side,R,fix,rem,pw=1):
    """matrices mu(1[s_fix], right=a, left=theta a') * prod over R in rem of exp(-pw K s_R s_thetaR); smallest eigenvalue over all patterns, relative to the largest"""
    ix,s,p=law(sites,K);d=len(R);assert all(theta(v) in ix for v in sites) and all(side(v)>0 for v in R) and all(side(v)==0 for v in fix)
    a=sum(((s>>ix[v])&1)<<i for i,v in enumerate(R));b=sum(((s>>ix[theta(v)])&1)<<i for i,v in enumerate(R));f=sum((((s>>ix[v])&1)<<i for i,v in enumerate(fix)),np.zeros_like(s))
    q=p.copy()
    for v in rem:q*=np.exp(-pw*K*(1-2*((s>>ix[v]^s>>ix[theta(v)])&1)))
    M=np.bincount((f<<2*d)|(a<<d)|b,q,1<<(2*d+len(fix))).reshape(-1,1<<d,1<<d);e=np.linalg.eigvalsh((M+M.transpose(0,2,1))/2);assert abs(M-M.transpose(0,2,1)).max()<1e-14
    return e.min()/e.max()
bx=lambda a,b,c:[v for v in itertools.product(a,b,c)]
Ks=(.1,.2,.221,.2289,.4,.8)
bond=lambda v:(1-v[0],v[1],v[2]);site=lambda v:(-v[0],v[1],v[2]);diag=lambda v:(v[1],v[0],v[2])
B1=bx(range(-1,3),range(2),range(2));B2=bx(range(-1,2),range(3),range(2));B3=bx(range(3),range(3),range(2))
import sys
for K in (Ks if len(sys.argv)<2 else ()):
    R=[v for v in B1 if v[0]>=1];c=[v for v in B1 if v[0]==1]
    r=[rp(B1,K,bond,lambda v:2*v[0]-1,R,[],c[:m]) for m in(0,2,4)];w=[rp(B1,K,bond,lambda v:2*v[0]-1,R,[],c[:2],2),rp(B1,K,bond,lambda v:2*v[0]-1,R,[],c,1.05)]
    fx=[v for v in B2 if v[0]==0];rs=[v for v in B2 if v[0]==1]
    q=[rp(B2,K,site,lambda v:v[0],rs,fx[:m]) if False else rp(B2,K,site,lambda v:v[0],rs,fx[:m],[]) for m in(0,3,6)]
    fd=[v for v in B3 if v[0]==v[1]];rd=[v for v in B3 if v[0]>v[1]];g=[rp(B3,K,diag,lambda v:v[0]-v[1],rd,fd[:m],[]) for m in(0,3,6)]
    print('RP K %.4f bond removed 0/2/4 of 4: %s | site fixed 0/3/6: %s | diag 0/3/6: %s | WRONG bond factor squared, 1.05: %s'%(K,*[' '.join('%.1e'%z for z in y) for y in(r,q,g,w)]),flush=True)
# 4x4x4 torus
L=4;n=16;S=1<<n;sp=1-2*((np.arange(S)[:,None]>>np.arange(n))&1).astype(np.int8);id2=lambda x,y:(x%L)*L+y%L
Hl=sum(sp[:,id2(x,y)].astype(int)*(sp[:,id2(x+1,y)]+sp[:,id2(x,y+1)]) for x in range(L) for y in range(L))
perm=[]
for tx,ty,fx_,fy,sw in itertools.product(range(4),range(4),(1,-1),(1,-1),(0,1)):
    perm.append([id2(*((fx_*x+tx,fy*y+ty) if not sw else (fy*y+tx,fx_*x+ty))) for x in range(4) for y in range(4)])
idx=np.arange(S);can=idx.copy()
for p in perm:
    m=np.zeros(S,np.int64)
    for i,j in enumerate(p):m|=((idx>>i)&1)<<j
    can=np.minimum(can,np.minimum(m,S-1-m))
rep,mult=np.unique(can,return_counts=True)
def E(v,K):# product coupling of two layers, v shape (S,m)
    a,b=np.exp(K),np.exp(-K);sh=v.shape;v=v.reshape((2,)*n+(-1,))
    for ax in range(n):x=np.take(v,0,ax);y=np.take(v,1,ax);v=np.stack([a*x+b*y,b*x+a*y],ax)
    return v.reshape(sh)
J=None;lam=lambda k:2*sum(1-np.cos(2*np.pi*q/L) for q in k)
for K in (.1,.2,.21,.2289,.3,.5):
    W=np.exp(K*(Hl-32));G=np.zeros((L,L,L));Z=0
    for i in range(0,len(rep),16):
        r=rep[i:i+16];v=np.zeros((S,len(r)));v[r,np.arange(len(r))]=1;u1=E(v,K)*W[:,None]*np.exp(-16*K);e1=E(u1,K)*np.exp(-16*K);u2=e1*W[:,None];e2=E(u2,K)*np.exp(-16*K);w=mult[i:i+16]*W[r]
        P1=u1*e2;P2=e1*u2;z=P2.sum(0);assert abs(P1.sum(0)/z-1).max()<1e-9;Z+=(w*z).sum()
        s0=sp[r].astype(float)
        for dz,P in((0,None),(1,P1),(2,P2)):
            m=s0*z[:,None] if P is None else (sp.T.astype(float)@P).T
            C=np.zeros((L,L))
            for dx in range(L):
                for dy in range(L):
                    C[dx,dy]=sum((w*s0[:,id2(x,y)]*m[:,id2(x+dx,y+dy)]).sum() for x in range(L) for y in range(L))/n
            G[:,:,dz]+=C
            if dz==1:G[:,:,3]+=C
    r_=(-np.arange(L))%L;G=(G+G.transpose(1,0,2))/2;G=(G+G[r_])/2;G=(G+G[:,r_])/2;G/=Z;Gh=np.fft.fftn(G).real;g=G[1,0,0];c0=2/np.tanh(2*K);assert abs(G[0,0,1]-g)<1e-9 and abs(G[0,0,0]-1)<1e-12
    q=max((lam(k)*Gh[k]/(c0-2*g),k) for k in itertools.product(range(L),repeat=3) if any(k));mn=min(Gh[k] for k in itertools.product(range(L),repeat=3))
    print('IR torus 4^3 K %.4f g %.6f q %.6f  max lambda*G/(c0-2g) = %.6f at %s ; same against 1/K %.6f ; min Ghat %.4f'%(K,g,Gh[0,0,0]/64,q[0],q[1],q[0]*(c0-2*g)*K,mn),flush=True)
print('RESULT small tests done %.0fs'%(time.time()-t0))
