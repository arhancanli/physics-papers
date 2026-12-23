"""Certificate, program C: levels of one block of five sites (Proposition 10.6 of the paper).  Needs numpy and python-flint.
usage: python certificate_c.py [t' U]          default 73/200 6/5 (the main example)

Basis: products of the states of the up and of the down electrons, sectors (Nup,Ndn).  Gauge of the paper: T01=T03=1, T13=t', T02=T04=-1, T24=-t'.
Method: the number of eigenvalues below a rational number is read off from an LDL^T decomposition in ball arithmetic (a pivot that contains 0 stops the program).
 (L1) no level with N=1,3,5,7,9 lies below E0+e(N), for rational e(N) printed below; E0 = lowest level with four electrons, enclosed.
 (L2) level order: the i-th level with j-2 electrons is not above the i-th level with j electrons, j=7,8,9,10, all i.
      For a grid x_0<x_1<... : #{levels(j-2) < x_m} >= #{levels(j) < x_{m+1}} for all m, no level(j) below x_0, all levels(j) below the last x.
      For j=6 the two spectra are equal by the symmetry of the block.
Floating point is used only to choose the shifts."""
import sys, numpy as np; from fractions import Fraction as Fr; from flint import arb, fmpq, ctx
ctx.prec=200; d,U=[Fr(s) for s in (sys.argv[1:3] if len(sys.argv)>2 else ('73/200','6/5'))]
ball=lambda f:arb(fmpq(Fr(f).numerator,Fr(f).denominator))
amp={(0,1):Fr(1),(0,3):Fr(1),(1,3):d,(0,2):Fr(-1),(0,4):Fr(-1),(2,4):-d}; amp.update({(b,a):v for (a,b),v in list(amp.items())})
ones=lambda m:bin(m).count('1'); S=[[m for m in range(32) if ones(m)==n] for n in range(6)]; I=[{m:i for i,m in enumerate(s)} for s in S]
def kin(n):
    K={}
    for j,m in enumerate(S[n]):
        for (p,q),t in amp.items():
            if m>>q&1 and not m>>p&1:
                r=m^(1<<q); K[I[n][r|1<<p],j]=K.get((I[n][r|1<<p],j),Fr(0))-t*(-1)**(ones(m&((1<<q)-1))+ones(r&((1<<p)-1)))
    return K
K=[kin(n) for n in range(6)]
def ham(a,b):
    na,nb=len(S[a]),len(S[b]); H=[[Fr(0)]*(na*nb) for _ in range(na*nb)]
    for i,x in enumerate(S[a]):
        for j,y in enumerate(S[b]): H[i*nb+j][i*nb+j]=U*sum((Fr(x>>s&1)-Fr(1,2))*(Fr(y>>s&1)-Fr(1,2)) for s in range(5))
    for (i,k),v in K[a].items():
        for j in range(nb): H[i*nb+j][k*nb+j]+=v
    for (i,k),v in K[b].items():
        for j in range(na): H[j*nb+i][j*nb+k]+=v
    return H
HH={(a,b):ham(a,b) for a in range(6) for b in range(a+1)}; memo={}
def below(k,s):                                # eigenvalues < s in the sector k
    if (k,s) in memo: return memo[k,s]
    H=HH[k]; n=len(H); A=[[ball(v) for v in r] for r in H]; neg=0; sb=ball(s)
    for i in range(n): A[i][i]-=sb
    for c in range(n):
        p=A[c][c]
        if not (p>0 or p<0): raise ArithmeticError('pivot contains 0: sector %s shift %s'%(k,s))
        neg+=bool(p<0); nz=[j for j in range(c+1,n) if not A[c][j].is_zero()]
        for i in nz:
            f=A[c][i]/p
            for j in nz:
                if j>=i: A[i][j]-=f*A[c][j]; A[j][i]=A[i][j]
    memo[k,s]=neg; return neg
secs=lambda N:[(a,N-a) for a in range(6) if 0<=N-a<=a]; mult=lambda k:1 if k[0]==k[1] else 2
count=lambda N,s:sum(mult(k)*below(k,s) for k in secs(N)); dim=lambda N:sum(mult(k)*len(HH[k]) for k in secs(N))
fl={N:np.sort(np.concatenate([np.repeat(np.linalg.eigvalsh(np.array(HH[k],float)),mult(k)) for k in secs(N)])) for N in range(11)}
rat=lambda z:Fr(int(np.floor(z*2**40)),2**40); E0=fl[4][0]; lo,hi=rat(E0-1e-9),rat(E0+1e-9); ok=True
c4=(count(4,lo),count(4,hi)); c6=(count(6,lo),count(6,hi)); ok&=c4==c6==(0,1); print('C: E0 in [%.10f,%.10f]; levels below the ends: N=4 %s, N=6 %s'%(lo,hi,c4,c6))
even=sum(count(N,lo) for N in (0,2,8,10)); ok&=even==0; print('C: levels with N=0,2,8,10 below E0:',even)
want={1:Fr(36,10),3:Fr(45,100),5:Fr(79,10000),7:Fr(45,100),9:Fr(36,10)}
if len(sys.argv)>2: want={N:max(Fr(0),Fr(int((fl[N][0]-E0)*10000)-1,10000)) for N in want}
for N,e in want.items(): c=count(N,hi+e); ok&=(c==0); print('C: (L1) N=%d: levels below E0+%s: %d   (floating point value of the lowest level %.6f)'%(N,float(e),c,fl[N][0]-E0))
for j in (7,8,9,10):
    dj=min(fl[j]-fl[j-2][:len(fl[j])]); h=min(Fr(2,5),Fr(int(dj*50),100)); x=[rat(fl[j][0])-Fr(1,64)]
    if h<=0: ok=False; print('C: (L2) j=%d: level order fails in floating point (%.4f)'%(j,dj)); continue
    while x[-1]<=fl[j][-1]: x.append(x[-1]+h)
    a=[count(j,s) for s in x]; b=[count(j-2,s) for s in x[:-1]]; good=a[0]==0 and a[-1]==dim(j) and all(b[m]>=a[m+1] for m in range(len(b))); ok&=good
    print('C: (L2) j=%d -> %d: %d levels, %d shifts, step %s: %s   (smallest distance in floating point %.4f)'%(j,j-2,dim(j),len(x),h,'CERTIFIED' if good else 'FAILS',dj))
print('RESULT ok' if ok else 'RESULT REFUSED'); sys.exit(0 if ok else 1)
