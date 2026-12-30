# Trial states with n holes (n=1,2), momentum 0: exact integer sums N,T,B,A and Coulomb sum C (as a dictionary of r^2).
# e_n <= ( -T + J/2 (4n N - A + B) + V C ) / N.   writes the integer vectors to trial_states.txt
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, sys, math
D4=((1,0),(-1,0),(0,1),(0,-1))
def norm(h,F):
    s=min(h); return tuple(sorted((x-s[0],y-s[1]) for x,y in h)),frozenset((x-s[0],y-s[1]) for x,y in F)
def hops(h,F):
    for i,x in enumerate(h):
        for e in D4:
            y=(x[0]+e[0],x[1]+e[1])
            if y in h: continue
            G=set(F)
            if y in G: G.remove(y)
            else: G.add(x)
            k=list(h);k[i]=y
            s=1 if (len(k)==1 or k[0]<k[1]) else -1
            yield norm(k,G)+(s,)
def diag(h,F):
    a=sum(1 for i in range(len(h)) for j in range(i) if abs(h[i][0]-h[j][0])+abs(h[i][1]-h[j][1])==1)
    b=sum(1 for f in F for e in D4 if (f[0]+e[0],f[1]+e[1]) not in F and (f[0]+e[0],f[1]+e[1]) not in h)
    r2=(h[0][0]-h[1][0])**2+(h[0][1]-h[1][1])**2 if len(h)==2 else 0
    return a,b,r2
def space(n,depth):
    st=[norm([(0,0)],[])] if n==1 else [norm([(0,0),(0,1)],[]),norm([(0,0),(1,0)],[])]
    idx={s:i for i,s in enumerate(st)};cur=list(st)
    for d in range(depth):
        nx=[]
        for h,F in cur:
            for h2,F2,s in hops(h,F):
                if (h2,F2) not in idx: idx[(h2,F2)]=len(st);st.append((h2,F2));nx.append((h2,F2))
        cur=nx
    return st,idx
def sums(vec,st,idx):
    N=T=A=B=0;C={}
    for i,(h,F) in enumerate(st):
        x=vec[i]
        if x==0: continue
        a,b,r2=diag(h,F);N+=x*x;A+=a*x*x;B+=b*x*x
        if r2: C[r2]=C.get(r2,0)+x*x
        for h2,F2,s in hops(h,F):
            j=idx.get((h2,F2))
            if j is not None: T+=s*x*vec[j]
    return N,T,A,B,C
if __name__=="__main__":
    out=open(sys.argv[1],"w")
    for n,J,V in [(1,9,0),(2,9.5,3.9),(2,10.5,4.3),(2,12.3,5.0),(2,16.5,6.7),(2,25,10.2),(2,43,17.6)]:
        st,idx=space(n,5 if n==2 else 6);m=len(st);R=[];K=[];W=[];dd=[]
        for i,(h,F) in enumerate(st):
            a,b,r2=diag(h,F);dd.append(J/2*(4*n-a+b)+(V/math.sqrt(r2) if r2 else 0))
            for h2,F2,s in hops(h,F):
                j=idx.get((h2,F2))
                if j is not None: R.append(i);K.append(j);W.append(-s)
        H=sp.csr_matrix((W,(R,K)),shape=(m,m))+sp.diags(dd);w,v=sla.eigsh(H,k=1,which="SA");v=v[:,0]/abs(v[:,0]).max()
        X=[int(round(20000*x)) for x in v];keep=[(st[i],X[i]) for i in range(m) if X[i]]
        N,T,A,B,C=sums(X,st,idx)
        print(n,J,V,"states",m,"kept",len(keep),"eig %.6f"%w[0],"N",N,"T",T,"A",A,"B",B)
        out.write("STATE %d %s %s %d\n"%(n,J,V,len(keep)))
        for (h,F),x in keep: out.write(" ".join("%d,%d"%p for p in h)+" | "+" ".join("%d,%d"%p for p in sorted(F))+" | %d\n"%x)
        out.write("SUMS %d %d %d %d %s\n"%(N,T,A,B,";".join("%d:%d"%kv for kv in sorted(C.items()))))
