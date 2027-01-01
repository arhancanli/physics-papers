# Constants of the three one-number rules, k_B = hbar = T = 1. Own program, floating point.
# one band: r = largest eigenvalue of K(n,m)/sqrt((2n+1)(2m+1)), n,m >= 0,
# K(n,m) = L(n-m) + L(n+m+1) (n != m), K(n,n) = L(2n+1) - 2 sum_{j=1..n} L(j), L(j) = int a2F(W) 2W/(W^2+(2 pi j)^2) dW
import numpy as np, sys
def top(L):                                  # L[j], j = 0 .. 2N
    N=(len(L)-1)//2; n=np.arange(N); c=np.concatenate([[0.],np.cumsum(L[1:N])])
    K=L[abs(n[:,None]-n[None])]+L[n[:,None]+n[None]+1]; K[n,n]=L[2*n+1]-2*c
    return np.linalg.eigvalsh(K/np.sqrt(np.outer(2*n+1,2*n+1)))[-1]
def unit(W,N): j=np.arange(2*N+1); return 2*W/(W*W+(2*np.pi*j)**2)      # a2F = delta(W'-W)
def golden(f,a,b,tol=1e-7):
    g=(5**.5-1)/2; c,d=b-g*(b-a),a+g*(b-a); fc,fd=f(c),f(d)
    while b-a>tol:
        if fc<fd: b,d,fd=d,c,fc; c=b-g*(b-a); fc=f(c)
        else: a,c,fc=c,d,fd; d=a+g*(b-a); fd=f(d)
    return (a+b)/2,f((a+b)/2)
def rise(W): return np.pi*np.tanh(W/2)                                  # Gamma(high)-Gamma(0) of a unit boson
def main():
    print('rule 1: rise of -Im Sigma (half width) over k T_c'); v=[]
    for N in (50,100,200,400):
        W,c=golden(lambda W:rise(W)/top(unit(W,N)),5,11,1e-5); v.append(c); print('  cut-off %4d  boson energy %.3f kT  constant %.7f'%(N,W,c))
    a,b,c=v[-3:]; C=c-(b-c)**2/((a-b)-(b-c)); print('  extrapolated %.6f ; full width: %.5f'%(C,2*C))
    k=0.0861733326
    for Tc in (10,92,134): print('  T_c %3d K: k T_c = %.3f meV, rise of half width %.1f meV, of full width %.1f meV'%(Tc,k*Tc,C*k*Tc,2*C*k*Tc))
    print('rule 1 by boson energy (W/kT: needed rise/kT, needed lambda)')
    for W in (2,4,6,7.49,10,15,20,30,50): r=top(unit(W,300)); print('  %5.2f  %6.2f  %6.3f'%(W,rise(W)/r,2/W/r))
    print('rule 2: kT/W_max : needed lambda'); print('  '+' | '.join('%.3f %.4f'%(x,2*x/top(unit(1/x,400))) for x in (.01,.03,.1,.2,.3)))
    W,m=golden(lambda W:-top(unit(W,300)),3,12,1e-4); print('rule 3: kT <= %.5f int a2F (boson at %.2f kT)'%(-m,W))
    N=800; print('        kT <= %.5f sqrt(2 int W a2F) (limit of large boson energy, direct kernel 1/j^2)'%np.sqrt(top(np.concatenate([[0.],1/(2*np.pi*np.arange(1,2*N+1))**2]))))
    return C
if __name__=='__main__':
    C=main(); ok=abs(C-13.593)<5e-4; bad=abs(C/2-13.593)<5e-4      # must fail: half the rise
    print('constants',('OK' if ok else 'FAILED'),'| control (wrong factor 2) refused:',not bad); sys.exit(0 if ok and not bad else 1)
