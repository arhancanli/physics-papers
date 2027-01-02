# small tools shared by the programs: checks, memory limit, spin matrices
import numpy as np, resource, sys
bad=[0]
def peak():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform=='darwin' else 2**10)
    if m>275: print("STOP, memory",m); sys.exit(1)
    return m
def check(ok,text):
    print(("PASS " if ok else "FAIL ")+text,flush=True); bad[0]+=(not ok); peak()
def end():
    print("peak memory MB %.0f"%peak()); print("RESULT: all passed" if not bad[0] else "RESULT: FAILED"); sys.exit(1 if bad[0] else 0)
def splus(j2):                      # S^+ of one spin j = j2/2, basis m = j, j-1, ...
    j=j2/2; m=j-np.arange(j2+1); return np.diag(np.sqrt(j*(j+1)-m[1:]*(m[1:]+1)),1)
def group(M):                       # S^+ and S^3 of M spins 1/2, all multiplets with their multiplicities
    from math import comb
    bl=[]
    for k in range(M//2+1): bl+=[M-2*k]*(comb(M,k)-(comb(M,k-1) if k else 0))
    n=sum(b+1 for b in bl); S=np.zeros((n,n)); z=np.zeros(n); i=0
    for b in bl: S[i:i+b+1,i:i+b+1]=splus(b); z[i:i+b+1]=b/2-np.arange(b+1); i+=b+1
    return S,z
def site(op,x,n):
    d=op.shape[0]; return np.kron(np.kron(np.eye(d**x),op),np.eye(d**(n-1-x)))
