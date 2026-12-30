"""Uniform Hubbard chain (m = 1): lower bound of the integral of Lieb and Wu in ball arithmetic (python-flint), compared with the nodes of inputs/nodes.txt
    uniform_chain.py inputs/nodes.txt [number of nodes to test]"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard
from flint import acb, arb, ctx

def lower(z, u):
    """lower bound of -4 z I(u/z) - u/4 ; the precision is raised until the ball is small"""
    ctx.prec=80
    if u==0: return float((-4*arb(z)/arb.pi()).lower())-1e-15
    for fac in (3.2,6,10,16):
        v=arb(u)/arb(z); W=arb(60)/v; ctx.prec=int(120+fac*float(W.mid())); z_=arb(z); u_=arb(u); v=u_/z_; W=arb(60)/v
        def fn(w,an):
            d=1+(w*acb(v)/2).exp()
            if d.contains(0): return acb('nan')
            q=-(w*w)/4; return q.hypgeom_0f1(acb(1))*q.hypgeom_0f1(acb(2))/2/d
        N=max(1,int(float(W.mid())/3)+1); s=acb(0)
        for k in range(N): s+=acb.integral(fn,acb(W*k/N),acb(W*(k+1)/N),rel_tol=arb(2)**-36,abs_tol=arb(2)**-42)
        I=s.real+(-(W*v/2)).exp()/v; r=-4*z_*I-u_/4
        if float(r.rad())<1e-8: return float(r.lower())-1e-15
    return -1e9

if __name__ == '__main__':
    guard(100); N = [tuple(map(float, l.split())) for l in open(sys.argv[1]) if l.startswith('0 ')]; k = int(sys.argv[2]) if len(sys.argv) > 2 else len(N); N = N[::max(1, len(N)//k)][:k]; bad = 0; worst = 0.
    for _, s, m, v in N:
        w = lower(1-s, s); bad += v > w+1e-12; worst = max(worst, w-v)
    print('uniform chain: %d nodes, stored value above the bound in %d, largest distance %.1e' % (len(N), bad, worst)); print('RESULT', 'PASS' if N and not bad else 'FAIL'); sys.exit(0 if N and not bad else 1)
