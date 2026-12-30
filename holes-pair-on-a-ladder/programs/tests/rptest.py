"""brute force test of the mirror inequality 2E(X|Y) >= E(X|thX)+E(thY|Y) on rings (two cuts) and open ladders (one cut): blocks of m rungs with random real inner couplings; cut bonds carry exchange only.
variants: ok / Jcut<0 / hopping through the cut / no mirror (translated copy)"""
import numpy as np, subprocess, sys
rng=np.random.default_rng(3)
def blk(m,realistic):
    b=[]; r=(lambda a: a) if realistic else (lambda a: a*rng.normal())
    for x in range(m): b.append((2*x,2*x+1,r(1.),r(.8)))
    for x in range(m-1):
        for l in (0,1): b.append((2*x+l,2*x+2+l,r(1.),r(.4)))
    return b,[0.0 if realistic else .5*rng.normal() for _ in range(2*m)]
def mir(B,m):
    b,mu=B; f=lambda s:2*(m-1-s//2)+s%2; return [(f(a),f(c),t,J) for a,c,t,J in b],[mu[f(s)] for s in range(2*m)]
def job(blocks,hs,m,Jc,tc,ring):
    """energy with all spins: lowest over twoSz = parity (contains every multiplet)"""
    M=len(blocks); L=2*m*M; bonds=[]; mu=[]; lab=[]
    for i,(b,u) in enumerate(blocks): bonds+=[(a+2*m*i,c+2*m*i,t,J) for a,c,t,J in b]; mu+=u; lab+=[i]*(2*m)
    for i in range(M if ring else M-1):
        for l in (0,1): bonds.append((2*m*i+2*(m-1)+l,(2*m*(i+1)+l)%L,tc,Jc))
    nh=sum(hs); s="%d %d %d\n%d\n"%(L,nh,(L-nh)%2,len(bonds))+"".join("%d %d %.15g %.15g\n"%b for b in bonds)+" ".join("%.15g"%z for z in mu)+"\n"+" ".join(map(str,lab))+"\n%d "%M+" ".join(str(h if tc==0 else -1) for h in hs)+"\n"
    return s
def run(js): return list(map(float,subprocess.run(["./tjgen"],input="".join(js),capture_output=True,text=True).stdout.split()))
def test(m,ring,hx,hy,var,n,realistic=False):
    js=[]
    for _ in range(n):
        X=blk(m,realistic);Y=blk(m,realistic); Jc=.4 if realistic else abs(rng.normal())+.1; tc=0
        if var=="Jneg": Jc=-Jc
        if var=="hop": tc=1.0 if realistic else 1.0*abs(rng.normal())
        tX,tY=(X,Y) if var=="nomirror" else (mir(X,m),mir(Y,m))
        js+=[job([X,Y],[hx,hy],m,Jc,tc,ring),job([X,tX],[hx,hx],m,Jc,tc,ring),job([tY,Y],[hy,hy],m,Jc,tc,ring)]
    e=np.array(run(js)).reshape(-1,3); d=2*e[:,0]-e[:,1]-e[:,2]; return d.min(),(d<-1e-7).sum(),len(d)
for m in (1,2,3):
    for ring in (True,False):
        for hx,hy in ((0,0),(1,0),(2,0),(1,1),(2,1),(1,2),(2,2)):
            if hx>2*m or m==3 and (hx,hy) not in ((0,0),(1,0),(2,0),(1,1)): continue
            n={1:150,2:60,3:12}[m]; print("m",m,"ring" if ring else "open","holes",hx,hy," ".join("%s min %.4f viol %d/%d |"%((v,)+test(m,ring,hx,hy,v,n)) for v in ("ok","Jneg","nomirror")),flush=True)
print("realistic, m=2 ring (1,0) ok",test(2,True,1,0,"ok",1,True),"m=3",test(3,True,1,0,"ok",1,True))
print("hopping through the cut (total hole numbers 1; 2 and 0): random",[test(m,True,1,0,"hop",40) for m in (1,2)],"realistic",[test(m,True,1,0,"hop",1,True) for m in (2,3)])
# chessboard with single rungs on rings: (1/2M) sum E(A_i th A_i ...) <= E(A_1..A_2M), and energy per rung increasing with even length, odd length as wrong variant
def ringE(L): return run([job([blk(1,True)]*L,[0]*L,1,.4,0,True)])[0]/L
print("energy per rung of rings L=2..8:",[round(ringE(L),6) for L in range(2,9)])
bad=0;mn=9
for _ in range(40):
    A=[blk(1,False) for _ in range(6)]; h=[int(z) for z in rng.integers(0,2,6)]; Jc=abs(rng.normal())+.1; js=[job(A,h,1,Jc,0,True)]+[job([A[i]]*6,[h[i]]*6,1,Jc,0,True) for i in range(6)]; e=run(js); d=e[0]-sum(e[1:])/6; mn=min(mn,d); bad+=d<-1e-7
print("chessboard 6 single rungs, random holes 0/1: min",round(mn,5),"violations",bad,"/40")
