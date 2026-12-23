# Test of the sign rule for the holes: ordinary fermions (with the sign that counts the electrons passed) against the representation of
# Section 4 (holes are spinless fermions, amplitude +t, spins carried along). Spectra on open 3x3 and 4x3 clusters with one and two holes.
import itertools, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
def cluster(LX,LY,nh,J,mode):
    n=LX*LY; S=list(range(n)); bonds=[(y*LX+x,y*LX+x+1) for y in range(LY) for x in range(LX-1)]+[(y*LX+x,(y+1)*LX+x) for y in range(LY-1) for x in range(LX)]
    st={}; 
    for h in itertools.combinations(S,nh):
        for sp_ in itertools.product((1,2),repeat=n-nh):
            if abs(2*sum(1 for s in sp_ if s==1)-(n-nh))>1: continue
            c=[0]*n; k=0
            for i in S:
                if i not in h: c[i]=sp_[k]; k+=1
            st[tuple(c)]=len(st)
    r=[];q=[];v=[]
    for c,i in st.items():
        e=0
        for a,b in bonds:
            if c[a] and c[b]: e+=J*((0.25 if c[a]==c[b] else -0.25)-0.25)
            elif c[a] or c[b]:
                x,y=(a,b) if c[b] else (b,a)   # hole x, electron y : c^+_x c_y
                d=list(c); d[x]=c[y]; d[y]=0
                lo,hi=min(x,y),max(x,y)
                if mode=='JW': amp=-1.0*(-1)**sum(1 for z in range(lo+1,hi) if c[z])     # sign = electrons in between
                else: amp=+1.0*(-1)**sum(1 for z in range(lo+1,hi) if not c[z])            # sign = holes passed (ordered hole string)
                r.append(st[tuple(d)]);q.append(i);v.append(amp)
        r.append(i);q.append(i);v.append(e)
    M=sp.csr_matrix((v,(r,q)),shape=(len(st),)*2); assert abs(M-M.T).max()<1e-12
    return np.linalg.eigvalsh(M.toarray()) if len(st)<3000 else np.sort(sl.eigsh(M,k=6,which="SA",ncv=60)[0])
bad=0
for sh in ((3,3),(4,3)):
    for nh in (1,2):
        for J in (0.4,1.0):
            a,b=cluster(*sh,nh,J,'JW'),cluster(*sh,nh,J,'rep'); m=abs(a-b).max(); bad+=int(m>1e-8)
            print("cluster",sh,"holes",nh,"J",J,"lowest %.6f"%a[0],"max difference of the levels (all levels if below 3000 states) %.1e"%m)
print('RESULT',bad==0); raise SystemExit(0 if bad==0 else 2)
