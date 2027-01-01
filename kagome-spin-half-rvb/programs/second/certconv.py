# Candidate of the FIRST program (file sROWS_p_Y.npz or sROWS_m_Y.npz of its search) -> checked by cert.py, sector by sector.
# certconv.py KIND:ROWS nA PROCS FILE [sectors]
# Nothing of the file is trusted: M, l, Z are free numbers of the Lemma (a wrong translation can only make the check fail); t is found here.
# Format: V (rows) and l over the words of N Z u v U V per open step: N = diag(1,r,r), Z = diag(1,-r,-r), u = |0><1|, v = |0><2|, U = |1><0|, V = |2><0| on the own
# label, singlets with 1/sqrt 2, form = 2r x bond form on every open step but w; rU_j = Z on the highest weights of spin j/2 in the basis hw(); legs by the angle round
# the middle of the half.  tp: tT + E >= 0 (here sgn -1), tm: tT - E >= 0 (here sgn +1).
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from red import *
import cert, itertools
from exactsym import exact,selfadjoint
from smpo import pos
P=lambda *a,**b: print(*a,**dict(b,flush=True))
def hw(n):                              # the basis of highest weights in which the file gives Z (sparse, first leg slowest)
    import scipy.sparse as sp
    U3=np.eye(3); H={0:sp.csc_matrix(np.ones((1,1)))}; e=[sp.csc_matrix(U3[:,[l]]) for l in range(3)]; JM=sp.csr_matrix((1,1)); dn=sp.csr_matrix(([1.],([2],[1])),shape=(3,3))
    for q in range(n):
        N={}
        for j,X in H.items():
            N.setdefault(j,[]).append(sp.kron(X,e[0],'csc')); N.setdefault(j+1,[]).append(sp.kron(X,e[1],'csc'))
            if j>0: N.setdefault(j-1,[]).append((math.sqrt(j)*sp.kron(X,e[2],'csc')-sp.kron(JM@X,e[1],'csc')/math.sqrt(j))/math.sqrt(j+1))
        H={j:sp.hstack(L,'csc') for j,L in N.items()}; JM=sp.kron(JM,sp.identity(3),'csr')+sp.kron(sp.identity(3**q),dn,'csr')
    return H
def structure(M,l,nl,eps):              # exact blocks of charge and parity, exactly invariant under the rotation by pi (as red.candidate)
    q=np.zeros(1,int); h=np.zeros(1,int); Pw,sP=cert.flipwords(nl)
    for _ in range(nl): q=(q[:,None]+np.array([0,0,-1,1,1,-1])[None]).ravel(); h=(h[:,None]+np.array([0,0,1,1,1,1])[None]).ravel()
    fl=lambda x:(lambda y:(y.__setitem__(Pw,sP*x),y)[1])(np.empty_like(x)); l=np.where((q!=0)|(h%2==1),0,l); l=(l+fl(l))/2; l[abs(l)<1e-12*abs(l).max()]=0; F=np.zeros((len(q),)*2); F[Pw,np.arange(len(q))]=sP
    lost=max(abs(M[(q[:,None]!=q[None])|(h[:,None]%2!=h[None]%2)]).max(initial=0),abs(F@M@F.T-M).max()); M=(M+F@M@F.T)/2; mu=[];v=[];qq=[]
    for q0 in range(0,nl+1):
        for p in (0,1):
            I=np.where((q==q0)&(h%2==p))[0]
            if len(I)==0: continue
            m=M[np.ix_(I,I)]+eps*np.eye(len(I))
            if q0>0:
                e,w=np.linalg.eigh(m)
                for i in range(len(I)): y=np.zeros(len(q)); y[I]=w[:,i]; mu+=[max(e[i],0.)]*2; v+=[y,fl(y)]; qq+=[q0,-q0]
            else:
                e,w=np.linalg.eigh(F[np.ix_(I,I)])
                for sg in (1,-1):
                    B=w[:,abs(e-sg)<1e-9]
                    if B.shape[1]==0: continue
                    e1,w1=np.linalg.eigh(B.T@m@B); w1=B@w1
                    for i in range(len(e1)): y=np.zeros(len(q)); y[I]=w1[:,i]; y=(y+sg*fl(y))/2; mu.append(max(e1[i],0.)); v.append(y); qq.append(0)
    return np.array(mu),np.array(v).T,l,np.array(qq),lost
def main():
    T0=time.time(); k,rw=sys.argv[1].split(':'); hx=None if rw=='3' else rows_patch(int(rw)); f=np.load(sys.argv[4]); nm='p' if 'tp' in f.files else 'm'; sgn=-1 if nm=='p' else 1; g=int(f['g']); r=float(f['rc']); assert r==67/64 and int(f['m'])==1 and int(f['k0'])==0 and str(f['window'])=='S'
    P('candidate',os.path.basename(sys.argv[4]),'rows',str(f['rows']),'sign of the file',nm,'t of the file %.6f'%float(f['t'+nm]))
    H=Red.__new__(Red); H.net=Net(k,hx,int(sys.argv[2])); W=H.W=Words(H.net); n,nl=H.n,H.nl=H.net.n,H.net.nl; H.pool=Pool(int(sys.argv[3])); nA=H.net.nA; assert nl==g; H.js=list(range(n+1)); H.cols={}; H.d={}; H.UA,H.UB=fusion(nA),fusion(n-nA)
    for j in H.js:
        p=0;c=[]
        for a in range(nA+1):
            for b in range(n-nA+1):
                if abs(a-b)<=j<=a+b and (a+b+j)%2==0: z=H.UA[(a,a)].shape[1]*H.UB[(b,b)].shape[1]; c.append((a,b,p,z)); p+=z
        H.cols[j]=c,p; H.d[j]=p
    # legs of the file: angle of the middle of the leg round the mean of the centres of the triangles
    ce=np.mean([np.mean([pos(p) for p in t],0) for t in H.net.cell],0); mid=[np.mean([pos(p) for p in e],0) for e in H.net.legs]; ang=[math.atan2(m[1]-ce[1],m[0]-ce[0]) for m in mid]; od=np.argsort(ang); P('  legs in the order of the file:',[int(x) for x in od],'smallest difference of the angles %.3f'%np.diff(np.sort(ang)).min())
    # words of the file -> own labels; singlets +-1: factor 2^(-1/4) per spin label; the form of the file has 2r on every open step but w
    O=np.array([[1,r,0,0,0,0],[1,-r,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1.]]); T=np.ones((1,1)); h2=np.zeros(1,int); tr=np.zeros(1,int)
    for _ in range(nl): T=np.kron(T,O); h2=(h2[:,None]+np.array([0,2,1,1,1,1])[None]).ravel(); tr=(tr[:,None]*6+np.array([0,1,4,5,2,3])[None]).ravel()
    V=f['VU'+nm].astype(float)@T; l=f['lU'+nm].astype(float)@T; M=V.T@V; M=(M+M[np.ix_(tr,tr)])/2; l=(l+l[tr])/2       # map of the file: mean of V Z V^T and V^T Z V
    c_=2.0**(-h2/4); s_=2.0**((nl-1)/2)/(2*r)**(nl-1); M=M*np.outer(c_,c_)*s_; l=l*c_*s_
    mu,v,l,q,lost,_=exact(M,l,nl,float(os.environ.get('EPS','1e-7'))); c=dict(sgn=sgn,t=float(f['t'+nm]),mu=mu,v=v,l=l,q=q); tf=c['t']
    # the small matrix is positive only NEAR the t for which M, l were made (t is part of C'): start at the t of the file, go down as far as it holds
    ok2=cert.small(c,nl)[0]; t=cert.smallest_t(c,nl) if ok2 else tf; t2=math.ceil((t+2e-7)*1e6)/1e6
    if ok2 and t2<tf and cert.small(dict(c,t=t2),nl)[0]: c['t']=t2
    P('  M without charge, parity or rotation symmetry: %.1e;  small matrix at the t of the file (%.6f): %s, t used %.6f'%(lost,tf,ok2,c['t']))
    if not ok2: P('RESULT CERTCONV %s NOT certified: small matrix not positive at the t of the file'%sys.argv[1]); return
    # Z: highest weights of the file -> own highest weights, legs reordered, label 0 at the neighbour's end carries 2^(-1/4)
    X=hw(n); Z={}; pw=3**np.arange(n)[::-1]; bad=0.
    for j in H.js:
        dig=np.zeros((W.dim[j],n),int)
        for (a,b,p,(x,y)) in W.blk[j]: dig[p:p+x*y]=np.concatenate([np.repeat(W.dA[W.SA[a]],y,0),np.tile(W.dB[W.SB[b]],(x,1))],1)
        B=X.pop(j).tocsr()[dig[:,od]@pw].toarray(); O_=H.basis(j,j).T; bad=max(bad,abs((O_@B)@(O_@B).T-np.eye(H.d[j])).max()); B=O_@(2.0**(-.25*(dig==0).sum(1))[:,None]*B); z=f['rU%s_%d'%(nm,j)].astype(float); z=B@((z+z.T)/2)@B.T; Z[j]=(z+z.T)/2; del B,O_,z
    P('  basis of the file against the own one: %.1e  %.0fs %.0fMB'%(bad,time.time()-T0,rss()))
    H.Ni={j:np.eye(H.d[j]) for j in H.js}; sec=[int(x) for x in sys.argv[5].split(',')] if len(sys.argv)>5 else None
    ok=cert.check(W,c,lambda m:H.zsector(Z,m),H.pool,log=P,order=sec)
    if 'CONTROL' in os.environ:         # false statement: t of the control
        P('CONTROL t %.6f with the same M, l: %s'%(float(os.environ['CONTROL']),'accepted' if cert.small(dict(c,t=float(os.environ['CONTROL'])),nl)[0] else 'refused'))
    P('RESULT CERTCONV %s %sE/T <= %.6f %s  %.0fs %.0fMB'%(sys.argv[1],'' if sgn>0 else '-',c['t'],'CERTIFIED' if ok else 'NOT certified in all sectors',time.time()-T0,rss()))
if __name__=='__main__': main()
