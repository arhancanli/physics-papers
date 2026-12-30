# Trial states with two holes at total momentum K0 (translation by s together with a flip of all labels if s is odd: sign (-1)^{s_x+s_y}); integer coefficients, exact sums.
# e2 <= ( -t*N1 + t'*N2 + J/2*(8*N - A + B) + V*sum_r C_r/r ) / N.    usage: trial_make.py OUT NCONF   one state per cell (J-interval, x-interval), made at the centre of the cell
import sys,os,math,subprocess,json,numpy as np,scipy.sparse as sp,scipy.sparse.linalg as sla
from corners import JL,XL,vlo,vhi
S=os.environ.get("BIN",".")
D4=((1,0),(-1,0),(0,1),(0,-1));DG=((1,1),(1,-1),(-1,1),(-1,-1))
def load(fn):
    st=[]
    for l in open(fn):
        a,b=l.split("|");a=list(map(int,a.split()));b=list(map(int,b.split()));st.append((tuple(zip(a[::2],a[1::2])),frozenset(zip(b[::2],b[1::2]))))
    return st
def hops(h,F):
    # yields (configuration in normal form, kind 0 = length one / 1 = diagonal, sign of the exchange times translation)
    for k in (0,1):
        x=h[k]
        for kind,ds in ((0,D4),(1,DG)):
            for e in ds:
                y=(x[0]+e[0],x[1]+e[1])
                if y in h: continue
                G=set(F);d=y in G;G.discard(y)
                if d==(kind==1): G.add(x)
                m=[h[0],h[1]];m[k]=y;sg=1
                if m[1]<m[0]: m.reverse();sg=-1
                o=m[0]
                if (o[0]+o[1])&1: sg=-sg
                yield (((0,0),(m[1][0]-o[0],m[1][1]-o[1])),frozenset((a-o[0],b-o[1]) for a,b in G)),kind,sg
def diag(h,F):
    b=sum(1 for f in F for e in D4 if (f[0]+e[0],f[1]+e[1]) not in F and (f[0]+e[0],f[1]+e[1]) not in h)
    r2=(h[0][0]-h[1][0])**2+(h[0][1]-h[1][1])**2;return int(r2==1),b,r2
def sums(st,X,idx):
    N=N1=N2=A=B=0;C={}
    for i,(h,F) in enumerate(st):
        x=X[i]
        if not x: continue
        a,b,r2=diag(h,F);N+=x*x;A+=a*x*x;B+=b*x*x;C[r2]=C.get(r2,0)+x*x
        for c,kind,sg in hops(h,F):
            j=idx.get(c)
            if j is not None and X[j]:
                if kind: N2+=sg*x*X[j]
                else: N1+=sg*x*X[j]
    return N,N1,N2,A,B,C
def energy(s,J,V,t,tp): N,N1,N2,A,B,C=s;return (-t*N1+tp*N2+J/2*(8*N-A+B)+V*sum(c/math.sqrt(r) for r,c in C.items()))/N
def make(J,V,tp,nconf,tag):
    fn=S+"/dump_"+tag;subprocess.run([S+"/energies","2","%.12g"%J,str(nconf),"0","c","%.12g"%V],env=dict(os.environ,TP="%.12g"%tp,KX="1",KY="1",DUMP=fn),stdout=subprocess.DEVNULL,check=True)
    st=load(fn);idx={c:i for i,c in enumerate(st)};R=[];K=[];W=[];dg=[]
    for i,(h,F) in enumerate(st):
        a,b,r2=diag(h,F);dg.append(J/2*(8-a+b)+V/math.sqrt(r2))
        for c,kind,sg in hops(h,F):
            j=idx.get(c)
            if j is not None: R.append(i);K.append(j);W.append(sg*(tp if kind else -1.))
    H=sp.csr_matrix((W,(R,K)),shape=(len(st),)*2)+sp.diags(dg);assert abs(H-H.T).max()<1e-12
    w,v=sla.eigsh(H,k=1,which="SA");v=v[:,0];v/=abs(v).max();return st,idx,v,w[0]
if __name__=="__main__":
    out=open(sys.argv[1],"w");nc=int(sys.argv[2])
    for a in range(len(JL)-1):
        for b in range(len(XL)-1):
            tau=[0. if J=="inf" else 1./J for J in JL[a:a+2]];J=2/sum(tau)
            if JL[a+1]=="inf": J=1.7*JL[a]
            x=(XL[b]+XL[b+1])/2;v=(vlo(x)+vhi(x))/2
            st,idx,vec,w=make(J,v*J,x*J,nc,"c%d%d"%(a,b));X=[int(round(20000*z)) for z in vec];s=sums(st,X,idx);n=sum(1 for z in X if z)
            print("cell J%s-%s x%d: centre J=%.3f V=%.4f tp=%.4f eig %.6f integer state %.6f kept %d of %d"%(JL[a],JL[a+1],b,J,v*J,x*J,w,energy(s,J,v*J,1.,x*J),n,len(st)),flush=True)
            out.write("STATE %d %d %d\n"%(a,b,n))
            for (h,F),z in zip(st,X):
                if z: out.write("%d %d | %s | %d\n"%(h[1]+(" ".join("%d,%d"%p for p in sorted(F)),z)))
            out.write("SUMS %d %d %d %d %d %s\n"%(s[:5]+(";".join("%d:%d"%kv for kv in sorted(s[5].items())),)))
