# Raw values against the enclosures of the leaves (floating point, plain midpoint rule in k1,k2: other coordinates than the certificate). sample.py N FILES
import sys,random
import numpy as np
random.seed(5); num=int(sys.argv[1]); pool=[]
for f in sys.argv[2:]:
    L=open(f).read().split('\n'); h=L[0].split(); 
    if h[1]!='tree': continue
    n=int(h[13]); R=(float(h[9]),float(h[15]),float(h[17])); st=[((int(h[11]),n.bit_length()-1),(0,0),(0,0))]
    for x in L[1:]:
        w=x.split()
        if not w or w[0] not in 'SL': break
        b=st.pop()
        if w[0]=='S':
            s=int(w[1]); i,a=b[s]; lo=list(b); hi=list(b); lo[s]=(2*i,a+1); hi[s]=(2*i+1,a+1); st+=[tuple(hi),tuple(lo)]
        else: pool.append(([(R[q]*b[q][0]/2**b[q][1],R[q]*(b[q][0]+1)/2**b[q][1]) for q in range(3)],[float(v) for v in w[2:]],int(w[1])))
n=1400; k=(np.arange(n)+.5)*np.pi/n; c1,c2=np.cos(k)[:,None],np.cos(k)[None,:]; bad=0; done=0; gap=9; cert=[p for p in pool if p[2]==6]
while done<num:
    B,v,r=random.choice(cert if done%2 else pool); p=[random.choice((a,b,random.uniform(a,b))) for a,b in B]
    if p[2]<.012: p[2]=B[2][1]
    if p[2]<.012: continue
    m,y,T=p; xi=m-2*(c1+c2); E=np.sqrt(xi*xi+(2*y*(c1-c2))**2)+1e-30; th=np.tanh(E/2/T)/E
    de=(xi*th).mean(); K=((c1-c2)**2*th).mean(); A2=((c1*c1+c2*c2-1)*th).mean(); BB=(c1*c2*th).mean(); done+=1
    q=[de-v[0],v[1]-de,K-v[2],v[3]-K,A2-BB-v[4],v[5]-BB]; gap=min(gap,min(q[4],q[5])); 
    if min(q)<-1e-9: bad+=1
print("RESULT",("OK" if bad==0 else "FAIL"),f"sample points {done}, outside their enclosure {bad}, smallest distance to the bounds of M, B {gap:.1e}, leaves in the logs {len(pool)}")
