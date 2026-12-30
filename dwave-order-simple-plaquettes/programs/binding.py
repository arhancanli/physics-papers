"""One square, third program: the entire spectrum for all U in a range, from exact characteristic polynomials (python-flint) of integer matrices and rigorous root balls;
between grid points: the sum of the k lowest levels of a block is concave in U (chords from below, extrapolated chords from above).
usage: binding.py pts U ... | root U1 U2 | cover U1 U2 STEP      (U, STEP: fractions)"""
import sys; from fractions import Fraction as F
from flint import fmpz_mat, fmpq, arb, ctx
ctx.prec=120
dim=256; bit=lambda s,k:s>>k&1
def sgn(s,p,q):
    lo,hi=min(p,q),max(p,q); return -1 if bin(s>>(lo+1)&((1<<(hi-lo-1))-1)).count('1')&1 else 1
blocks={}
for a in range(5):
    for b in range(a+1):                    # spin flip: N_up >= N_down is enough
        B=[s for s in range(dim) if bin(s&15).count('1')==a and bin(s>>4).count('1')==b]; ix={s:i for i,s in enumerate(B)}
        H=[[0]*len(B) for _ in B]; W=[bin(s&15&(s>>4)).count('1') for s in B]
        for s in B:
            for o in (0,4):
                for i in range(4):
                    for p,q in ((o+i,o+(i+1)%4),(o+(i+1)%4,o+i)):
                        if bit(s,q) and not bit(s,p): H[ix[s^(1<<p)^(1<<q)]][ix[s]]-=sgn(s,p,q)
        blocks[a,b]=(H,W)
def roots(key,u):                            # certified increasing list of the lowest levels with multiplicity, as arb balls
    H,W=blocks[key]; n=len(W); p,q=u.numerator,u.denominator
    M=fmpz_mat([[q*H[i][j]+(p*W[i] if i==j else 0) for j in range(n)] for i in range(n)])
    out=[]
    for r,m in M.charpoly().complex_roots(): out+=[r.real/q]*m if m else []
    assert len(out)==n; out.sort(key=lambda x:float(x.mid())); return out
lo=lambda x:x.lower(); A=lambda f:arb(fmpq(f.numerator,f.denominator))
def data(u):
    d={}
    for k in blocks:
        r=roots(k,u); d[k]=(r[0],r[0]+r[1] if len(r)>1 else None)
        if len(r)>1 and k in((1,1),(2,2)): assert (r[1]-r[0])>0
    return d
def binding(d): return (2*d[2,1][0]-d[2,2][0]-d[1,1][0])/2
if __name__=='__main__':
    m=sys.argv[1]
    if m=='pts':
        for s in sys.argv[2:]:
            u=F(s); d=data(u); e2,e4=d[1,1][0],d[2,2][0]; mu=(e4-e2)/2
            g={}
            for k in blocks:
                N=sum(k); g[k]=(d[k][0] if k not in((1,1),(2,2)) else d[k][1]-d[k][0])-e2-(N-2)*mu
            best=sorted(g.items(),key=lambda x:float(x[1].mid())); print(f"U={s}: Delta_pair=2g={(2*binding(d)).str(12)}  E2={e2.str(10)} E4={e4.str(10)} mu0={mu.str(8)}; lowest others (Nup,Ndn): "+', '.join(f'{k}:{v.str(6)}' for k,v in best[:4]))
    if m=='root':
        a,b=F(sys.argv[2]),F(sys.argv[3]); assert binding(data(a))>0 and binding(data(b))<0
        while b-a>F(1,10**12):
            c=(a+b)/2; c=F(c.limit_denominator(10**14)); x=binding(data(c))
            if x>0: a=c
            elif x<0: b=c
            else: break
        print('RESULT pairing sign change certified in',float(a),float(b))
    if m=='cover':
        a,b,h=map(F,sys.argv[2:5]); n=int((b-a)/h); assert a+n*h==b
        prev=data(a-h); cur=data(a); wg={}; 
        for t in range(n):
            u=a+t*h; nxt=data(u+h)
            # upper bounds of E2, E4 at both ends of [u,u+h] (linear in between): chord of the box before, extended; exact value at u
            U2=(cur[1,1][0],2*cur[1,1][0]-prev[1,1][0]); U4=(cur[2,2][0],2*cur[2,2][0]-prev[2,2][0])
            for k in blocks:
                N=sum(k)
                for z,dd in enumerate((cur,nxt)):
                    e2,e4=U2[z],U4[z]; pair=lambda N:e2+(N-2)*(e4-e2)/2
                    if k==(1,1): v=dd[k][1]-2*e2
                    elif k==(2,2): v=dd[k][1]-2*e4
                    else:
                        # level of the pair states at charge N: linear in (E2,E4); for N<2 the coefficient of E4 is negative, for N>4 that of E2: use lower chord there
                        c4=F(N-2,2); c2=1-c4; w2=e2 if c2>=0 else dd[1,1][0]; w4=e4 if c4>=0 else dd[2,2][0]
                        v=dd[k][0]-A(c2)*w2-A(c4)*w4
                    v=lo(v)
                    if k not in wg or v<wg[k][0]: wg[k]=(v,float(u+z*h))
            prev,cur=cur,nxt
        for k,(v,u) in sorted(wg.items(),key=lambda x:float(x[1][0].mid())): print(k,'min over the range >=',v.str(6),'near U =',u)
        print('RESULT cover',sys.argv[2:],'ALL POSITIVE' if all(v>0 for v,_ in wg.values()) else 'FAILED')
