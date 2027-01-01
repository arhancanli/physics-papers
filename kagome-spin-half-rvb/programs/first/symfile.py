"""symfile.py REDUCED.npz FULL.npz : candidate of s20c.py (one sign; upper half, highest weights) -> file for two30s.py / two30.py in which BOTH symmetries of window S hold EXACTLY (bit by bit):
 (R) rotation by pi, labels 1 -> 2, 2 -> -1 on every leg; on the letters of a bond u -> v, v -> -u, U -> V, V -> -U: the Kraus rows come in pairs (v, Rv), rows of charge 0 satisfy Rv = +-v, R lU = lU, and Z_(-m) = R Z_m R^T;
 (M) mirror image: the lower half is the upper half with the legs in reverse order and the factor (-1)^(number of labels 2); letters u <-> U, v <-> -V: VL_w = s_w VU_(Pw), the same for l.
Only m >= 0 of ZU is stored. env FULLZ=1: also ZU_(-m) and all ZL (file for the unchanged program two30.py). Nothing here is part of the proof: the checking program tests everything again."""
import sys,os; F30=os.environ.get('F30',os.path.dirname(os.path.abspath(__file__))); sys.path[:0]=[os.path.dirname(os.path.abspath(__file__)),F30]
from rvb import *; from mkcert import szbasis
import itertools
from symwords import *
if __name__=='__main__':
    D=np.load(sys.argv[1]); nm='p' if 'VUp' in D.files else 'm'; assert ('VUp' in D.files)!=('VUm' in D.files) and str(D['window'])=='S' and int(D['k0'])==0 and int(D['m'])==1; g=int(D['g']); W,p,s=wordmap(g,ROT); _,pm,sm=wordmap(g,MIR); out={k:D[k] for k in ('rc','g','m','k0','rows','window','t'+nm)}
    q=np.array([sum(CH[c] for c in w) for w in W]); V=D['VU'+nm].astype(float); rows=[]; par=np.array([sum(c in 'uvUV' for c in w)%2 for w in W])
    qs=[]
    for v in V: a={q[i] for i in np.nonzero(v)[0]}; assert len(a)==1; qs.append(a.pop())
    qs=np.array(qs); err=0.
    for k in sorted(set(abs(qs))):
        if k>0:
            A=V[qs==k]; rows+=list(A)+list(apply(p,s,A)); B=V[qs==-k]; err=max(err,abs(B.T@B-apply(p,s,A).T@apply(p,s,A)).max())
        else:                    # charge 0: M_0 = V^T V commutes with R (R^2 = (-1)^(spin labels) = 1 here); eigenvectors in the two spaces, made exact
            A=V[qs==0]; M=A.T@A; I=np.nonzero(q==0)[0]
            for z in (0,1):
                J=I[par[I]==z]
                if len(J)==0: continue
                Rm=apply(p,s,np.eye(len(W))[J])[:,J].T; assert np.array_equal(Rm@Rm,np.eye(len(J)))
                for sg in (1,-1):
                    Pj=(np.eye(len(J))+sg*Rm)/2; m=Pj@M[np.ix_(J,J)]@Pj; e,U=np.linalg.eigh((m+m.T)/2)
                    for x,y in zip(e,U.T):
                        if x<=1e-14*e[-1]: continue
                        v=np.zeros(len(W)); v[J]=np.sqrt(x)*y; v=(v+sg*apply(p,s,v))/2; rows.append(v)
    N=np.array(rows); err=max(err,abs(N.T@N-V.T@V).max()); l=D['lU'+nm].astype(float); l2=(l+apply(p,s,l))/2; l2[abs(l2)<1e-13]=0; out['VU'+nm]=N; out['lU'+nm]=l2
    out['VL'+nm]=apply(pm,sm,N); out['lL'+nm]=apply(pm,sm,l2); print('symfile: rows',len(V),'->',len(N),'change of M %.1e, of l %.1e; mirror against the file: M %.1e l %.1e'%(err,abs(l-l2).max(),abs(out['VL'+nm].T@out['VL'+nm]-D['VL'+nm].T@D['VL'+nm]).max(),abs(out['lL'+nm]-D['lL'+nm]).max()))
    js=[int(k.split('_')[1]) for k in D.files if k.startswith('rU%s_'%nm)]; n=int(round(np.log(sum((j+1)*len(D['rU%s_%d'%(nm,j)]) for j in js))/np.log(3))); sec,B=szbasis(n); lab=np.array(np.unravel_index(np.arange(3**n),(3,)*n)).T; pw=3**np.arange(n)[::-1]; pos=np.zeros(3**n,int)
    for m in sec: pos[sec[m]]=np.arange(len(sec[m]))
    ro=np.array([0,2,1])[lab]@pw; rs=(-1.)**(lab==2).sum(1); rev=lab[:,::-1]@pw          # R|x> = rs |ro(x)>
    for m in range(0,n+1):
        z=0
        for j in B:
            if m in B[j]: b=B[j].pop(m); z=z+(b@D['rU%s_%d'%(nm,j)].astype(float))@b.T; B[j].pop(-m,None)
        z=(z+z.T)/2
        if m==0: i=pos[ro[sec[0]]]; t=rs[sec[0]]; y=np.empty_like(z); y[np.ix_(i,i)]=z*t[:,None]*t[None,:]; z=(z+y)/2; z=(z+z.T)/2
        out['ZU%s_%d'%(nm,m)]=z
        if os.environ.get('FULLZ')=='1':
            if m: i=pos[ro[sec[m]]]; t=rs[sec[m]]; y=np.empty_like(z); y[np.ix_(i,i)]=z*t[:,None]*t[None,:]; out['ZU%s_%d'%(nm,-m)]=y
            for mm in {m,-m}: z1=out['ZU%s_%d'%(nm,mm)]; i=pos[rev[sec[mm]]]; t=rs[sec[mm]]; out['ZL%s_%d'%(nm,mm)]=(z1*t[:,None]*t[None,:])[np.ix_(i,i)]
    np.savez(sys.argv[2],**out); print('RESULT symfile sign',nm,'t %.6f'%float(D['t'+nm]),'legs of a half',n,'blocks',sum(1 for k in out if k[0]=='Z'))
