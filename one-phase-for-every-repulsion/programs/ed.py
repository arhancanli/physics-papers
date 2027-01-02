# ed.py n ... : exact diagonalisation (FLOATING POINT) of the electron ring of n cells against the floors of cells.txt. Whole Fock space for n <= 4; for n = 5, 6 the sectors with |N_up - n|, |N_dn - n| <= 2; n = 6 needs more than 400 MB and was not run
import gc,sys,time,importlib.util,os,numpy as np,scipy.sparse.linalg as sl
s=importlib.util.spec_from_file_location('t3',os.path.join(os.path.dirname(os.path.abspath(__file__)),'third.py')); T=importlib.util.module_from_spec(s); s.loader.exec_module(T)
F=[list(map(float,t)) for t in T.read(os.path.join(os.path.dirname(os.path.abspath(__file__)),'cells.txt'))]
def floor(U,r): U=abs(U); return .694/U if U>=320 else max(v[21] for v in F if v[2]<=U<=v[3] and v[4]<=r<=v[5])
PT=[(0.,0.),(0.,.25),(.5,.25),(1.,.12),(-2.,.25),(3.25,.3515625),(6.,.195),(8.,.25),(-20.,.3515625),(60.,.25),(200.,.3),(1000.,.25)]
def low(m,ku,kd,U,r,eu,ed,k):
    wa,As,Aw=T.hops(m,ku,eu); wb,Bs,Bw=T.hops(m,kd,ed); A=(As+r*Aw).astype(float).tocsr(); B=(Bs+r*Bw).astype(float).tocsr(); D=U*(T.nd(m,wa,wb)/2.-m/4.); da,db=len(wa),len(wb); d=da*db
    if d<=300:
        H=-np.kron(A.toarray(),np.eye(db))-np.kron(np.eye(da),B.toarray())+np.diag(D.ravel()); return np.linalg.eigvalsh(H)[:k]
    def mv(x): x=x.reshape(da,db); return (D*x-A@x-(B@x.T).T).ravel()
    e=np.sort(sl.eigsh(sl.LinearOperator((d,d),matvec=mv,dtype=float),k=k,which='SA',tol=1e-9,ncv=12 if d>2e5 else 24,return_eigenvectors=False)); gc.collect(); return e
if __name__=='__main__':
    bad=0; cnt=0; rat=[]
    for n in map(int,sys.argv[1:]):
        m=2*n; t=time.time(); pts=PT if n<6 else [PT[1],PT[5],PT[7]]
        for U,r in pts:
            out=[]; gs=9.
            for sg in (1,-1):
                L=[]
                for ku in range(m+1):
                    for kd in range(ku,m+1):           # swap of the species
                        if (ku,kd)>(m-kd,m-ku) or (n>4 and max(abs(ku-n),abs(kd-n))>2): continue
                        eu,ed=(sg*(1 if k%2 else -1) for k in (ku,kd)); L+=[(e,(ku,kd)) for e in low(m,ku,kd,U,r,eu,ed,2 if (ku,kd)==(n,n) else 1)]
                L.sort(); g=L[1][0]-L[0][0]; G=floor(U,r); ok=L[0][1]==(n,n) and g>G; bad+=not ok; cnt+=1; gs=min(gs,g); out.append('s %+d gap %.5f next level in %s'%(sg,g,L[1][1]))
            rat.append((gs/G,U,r,n)); print('n %d U %g r %g floor %.5f | %s | ratio %.1f'%(n,U,r,G,' | '.join(out),rat[-1][0]),flush=True)
        print('n',n,'%.0f s, peak %.0f MB'%(time.time()-t,T.peak()),flush=True)
    print('RESULT ed (FLOATING POINT): %d cases, ground state not in (n,n) or gap below the floor: %d; smaller gap of the two closings over floor from %.1f (U %g r %g n %d) to %.1f (U %g r %g n %d)'%((cnt,bad)+min(rat)+max(rat)),'OK' if cnt and not bad else 'FAIL')
