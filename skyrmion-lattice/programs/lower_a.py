"""Program A for the lower certificates.  Exact rational polynomials (FLINT); positivity on [0,1] by exact Taylor
expansion at midpoints with bisection.  usage: python3 lower_a.py RESULT.json"""
import json,os,sys
from flint import fmpq,fmpq_poly
HERE=os.path.dirname(os.path.abspath(__file__)); U=10**9; s=fmpq_poly([0,1]); one=fmpq_poly([1])
def cheb(n):                                        # T_0..T_n in the variable 2s-1
    T=[one,2*s-1]
    while len(T)<=n: T.append(2*(2*s-1)*T[-1]-T[-2])
    return T
T=cheb(16)
def q(x):                                           # decimal string to rational
    n,_,d=x.partition('.'); neg=n.startswith('-'); v=fmpq(int(n.replace('-','') or 0)*10**len(d)+int(d or 0),10**len(d)); return -v if neg else v
def positive(P):
    """on the piece of half width r about m: P(m) > sum_k |P_k(m)| r^k implies P > 0"""
    st=[(fmpq(0),fmpq(1))]; cnt=0
    while st:
        l,r=st.pop(); cnt+=1; m=(l+r)/2; w=(r-l)/2
        if cnt>5000: return False,cnt,'no decision after 5000 pieces'
        c=P(s+m).coeffs()
        if c[0]<=0: return False,cnt,'value %.2e at s=%.6f'%(int(c[0].p)/int(c[0].q),int(m.p)/int(m.q))
        if not c[0]-sum((abs(x)*w**(k+1) for k,x in enumerate(c[1:])),fmpq(0))>0: st+=[(l,m),(m,r)]
    return True,cnt,''
def build(o):
    h=q(o['h']); ell=q(o['ell']); c=fmpq(o['c'],10**6); av=lambda p:(lambda J:J(fmpq(1))-J(fmpq(0)))((2*s*p).integral())
    b=sum((fmpq(v,U)*T[k] for k,v in enumerate(o['b'])),fmpq_poly([0]))
    lam=sum((fmpq(v,U)*T[k+1] for k,v in enumerate(o['lam'])),fmpq_poly([0])); lam=lam+(ell-av(lam)); assert av(lam)==ell
    w=1-s*s
    if o['zero']:                                   # c = 0: b = s*beta, everything divided by s^2
        assert c==0; a=(1-2*s*s)*b+w*(b+s*b.derivative())+8*s*w; rhs=fmpq_poly([4*h])
    else: a=(1-2*s*s)*b+s*w*b.derivative()+8*s*s*w; rhs=4*h*s*s-2*c
    return 1-lam*lam,(1-lam*lam)*rhs-(a*a+b*b+2*lam*a*b)
def check(o):
    W,P=build(o); p,n,why=positive(P); w,n2,why2=positive(W); return bool(p and w),n,n2,why or why2,P.degree()
if __name__=="__main__":
    res=[]
    for o in json.load(open(HERE+'/certificates.json')):
        ok,n,n2,why,deg=check(o); res.append([o['h'],o['ell'],o['c'],ok])
        print(f"h={o['h']} ell={o['ell']} c={o['c']/1e6} {'holds' if ok else 'REFUSED: '+why} pieces={n},{n2} degree={deg}",flush=True)
    if len(sys.argv)>1: json.dump(res,open(sys.argv[1],'w'))
    k=sum(r[3] for r in res); print('RESULT lower_a',k,'of',len(res),'certificates hold','OK' if k==len(res)==74 else 'FAIL')
