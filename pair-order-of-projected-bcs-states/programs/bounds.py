# bounds.py [WMAX] : two-sided bounds for p(zeta) = lim (1/V) log sum_k zeta^k W_k, nearest-neighbour d-wave (= s-wave) state, square lattice.
# L_w = growth rate per row of the norm on a strip of width w whose two outer columns may only hold spin down (or be empty).
# Lemma: L_w/w <= p <= L_{w+2}/w.  Then convexity gives bounds for the fugacity zeta(x) and the pair amplitude per bond F = x/(2 sqrt(zeta)).
import sys, os, math, numpy as np, resource
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import strip as S
def setup(w,pol):
    B=[]
    for y in range(w):
        if y not in pol: B.append((y,y,1,1.0))
        if y+1<w and not (y in pol and y+1 in pol): B.append((y,y+1,0,-1.0))
    st,seq=S.chain(w,B)
    seq=[(a,b,{p:([] if (p==1 and t in pol) else E[p]) for p in E}) for t,(a,b,E) in enumerate(seq)]
    return st,seq
def finite(w,pol,rows,z):
    st,seq=setup(w,pol); R=S.mats(seq,z,False); i=st.index(tuple([0]*len(st[0]))); M=np.zeros((len(st),)*2); M[i,i]=1
    for _ in range(rows): M=S.apply(R,M)
    return M[i,i]
def brute(w,pol,rows,z):   # independent: operators on a dictionary of Fock states, forbidden spins removed
    b=[(x*w+y,(x+1)*w+y,1.) for x in range(rows-1) for y in range(w)]+[(x*w+y,x*w+y+1,-1.) for x in range(rows) for y in range(w-1)]
    cur={0:1.}; Z=1.; k=0
    while cur:
        k+=1;n={}
        for s,a in cur.items():
            for x,y,g in b:
                if s>>(2*x)&3 or s>>(2*y)&3: continue
                for o1,o2,q in((2*x,2*y+1,1),(2*x+1,2*y,-1)):
                    if (o1%2==0 and x%w in pol) or (o2%2==0 and y%w in pol): continue
                    c=(-1)**bin(s&((1<<o2)-1)).count("1"); u=s|1<<o2; c*=(-1)**bin(u&((1<<o1)-1)).count("1"); v=u|1<<o1
                    n[v]=n.get(v,0)+a*g*q*c/math.sqrt(2)/k
        Z+=sum(a*a for a in n.values())*z**(2*k); cur=n
    return Z
if __name__=="__main__":
    W=int(sys.argv[1]) if len(sys.argv)>1 else 6; ok=True
    if True:
        for z in(.8,3.):
            print("check transfer/enumeration, 3 rows, width 4, outer columns down only: %.10g %.10g"%(finite(4,{0,3},3,z),brute(4,{0,3},3,z)))
            full=finite(6,set(),2,z); lo=finite(3,{2},2,z)**2; up=finite(4,{3},2,z)**2; bad=finite(3,set(),2,z)**2
            print("  box 2x6 cut in two 2x3: lower %.6g <= Z %.6g <= upper %.6g : %s ; control without the extra column: %.6g >= Z is %s (must be False)"%(lo,full,up,lo<=full<=up,bad,bad>=full)); ok=ok and lo<=full<=up and bad<full and abs(finite(4,{0,3},3,z)/brute(4,{0,3},3,z)-1)<1e-9
    D=np.loadtxt(os.path.join(os.path.dirname(os.path.abspath(__file__)),"rates.txt"))[::8]
    for w in range(3,W+1):
        st,seq=setup(w,{0,w-1}); M=np.zeros((len(st),)*2); i=st.index(tuple([0]*len(st[0]))); M[i,i]=1; dev=0
        for row in D:
            M/=np.linalg.norm(M); old=0; R=S.mats(seq,math.exp(row[0]/2),False)
            for it in range(20000):
                N=S.apply(R,M); l=np.linalg.norm(N); M=N/l
                if abs(l-old)<1e-13*l and it>4: break
                old=l
            dev=max(dev,abs(math.log(l)-row[w-2]))
        ok=ok and dev<1e-5; print("width",w,"labels",len(st),"largest difference from rates.txt at 11 fugacities %.1e"%dev,"peak MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1048576),flush=True)
    print("bounds.py:","passed" if ok else "FAILED"); sys.exit(0 if ok else 1)
