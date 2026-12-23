# Tests on exactly solved small systems for the two sections that are new in version 2, in floating point; illustration only, no part of the proof.
# 1. strict convexity of the ground state energy in the particle number, S = 1/2, 1, 3/2;  2. components of the hard-core fold;  3. removing sites costs at least |h|/2 per site;
# 4. electrons that move only as on-site pairs, in the full space of electrons: no singly occupied site under the conditions of the theorem, and one outside them.
import numpy as np,itertools,sys,scipy.sparse as sp,scipy.sparse.linalg as sla
def fold_components(E,V):
    """hard-core fold: site states 0 empty, 1 P, 2 M, 3 both copies occupied; components of the hopping on the states with 2N particles and an even number of M; returns for each N the sizes and whether all states outside the largest one are alternating"""
    from scipy.sparse.csgraph import connected_components
    pw=4**np.arange(V);idx=np.arange(4**V);occ=(idx[:,None]//pw)%4;num=np.array([0,1,1,2])[occ].sum(1);even=(occ==2).sum(1)%2==0;up={0:{1:1,2:2},1:{1:3},2:{2:3},3:{}};I=[];J=[]
    for a,b in E:
        for x,y in ((a,b),(b,a)):
            for t in (1,2):            # a particle of type t hops from y to x
                for sx,u in up.items():
                    if t not in u: continue
                    for sy,v in up.items():
                        if t in v: k=np.nonzero((occ[:,x]==sx)&(occ[:,y]==v[t]))[0];I.append(k);J.append(k+(u[t]-sx)*pw[x]+(sy-v[t])*pw[y])
    lab=connected_components(sp.csr_matrix((np.ones(sum(map(len,I)),np.int8),(np.concatenate(I),np.concatenate(J))),shape=(4**V,)*2),directed=False)[1];out={}
    for N in range(1,V):
        s=np.nonzero(even&(num==2*N))[0];q,c=np.unique(lab[s],return_counts=True);big=q[np.argmax(c)];rest=s[lab[s]!=big]
        out[N]=(sorted(c.tolist(),reverse=True),all(all(occ[r,a] in (1,2) and occ[r,b] in (1,2) and occ[r,a]!=occ[r,b] for a,b in E) for r in rest))
    return out
CUBE=[(i,i^(1<<j)) for i in range(8) for j in range(3) if i<i^(1<<j)];T33=[(3*i+j,3*((i+1)%3)+j) for i in range(3) for j in range(3)]+[(3*i+j,3*i+(j+1)%3) for i in range(3) for j in range(3)]
def energies(E,V,S2,w=None):
    """lowest energy of -sum_b (S+_x S-_y + h.c.) for every particle number 0 ... S2*V"""
    q=S2+1;n=(np.arange(q**V)[:,None]//q**np.arange(V))%q;num=n.sum(1);out=[]
    for N in range(S2*V+1):
        s=np.nonzero(num==N)[0];pos=np.full(q**V,-1);pos[s]=np.arange(len(s));I=[];J=[];C=[]
        for a,b in E:
            for x,y in ((a,b),(b,a)): k=np.nonzero((n[s,x]<S2)&(n[s,y]>0))[0];I.append(k);J.append(pos[s[k]+q**x-q**y]);C.append(np.sqrt((n[s[k],x]+1.)*(S2-n[s[k],x])*n[s[k],y]*(S2-n[s[k],y]+1.)))
        if not I: out.append(0.);continue
        H=-sp.csr_matrix((np.concatenate(C),(np.concatenate(I),np.concatenate(J))),shape=(len(s),)*2)
        out.append(float(np.linalg.eigvalsh(H.toarray())[0] if len(s)<400 else sla.eigsh(H,1,which='SA',tol=1e-12)[0][0]))
    return np.array(out)
ok=True
for name,E,V,z in (('cube',CUBE,8,3),('torus 3x3',T33,9,4)):
    for S2 in (1,2,3):
        if (S2+1)**V>70000: continue
        e=energies(E,V,S2);d=e[2:]+e[:-2]-2*e[1:-1];sl=np.diff(e);g=min(d)>1e-6 and abs(sl[0]+z*S2)<1e-8 and abs(sl[-1]-z*S2)<1e-8;ok&=g;print('part 1: %s, S=%d/2: smallest E(N+1)+E(N-1)-2E(N) = %.4f; slopes from %.4f to %.4f, saturation field %d'%(name,S2,min(d),sl[0],sl[-1],z*S2),flush=True)
K44=[(i,4+j) for i in range(4) for j in range(4)]    # two copies of each site of a ring with four sites (S = 1)
for name,E,V in (('cube',CUBE,8),('torus 3x3',T33,9),('ring of 4, S=1 written with 2 copies per site',K44,8)):
    r=fold_components(E,V);g=all(len(c)==(3 if V==8 and N==4 else 1) and c[1:]==[1]*(len(c)-1) and a for N,(c,a) in r.items());ok&=g;print('part 2: fold on the',name,'components for N = 1, 2, ...:',[c for c,_ in r.values()],flush=True)
worst=9.
full={h:min(energies(CUBE,8,1)-h*(np.arange(9)-4)) for h in (0.,.5,1.5,2.5,2.9)}
for m in range(1,9):
    for A in itertools.combinations(range(8),m):
        r=[x for x in range(8) if x not in A];E=[(r.index(a),r.index(b)) for a,b in CUBE if a in r and b in r];e=energies(E,8-m,1)
        for h in full: worst=min(worst,min(e-h*(np.arange(9-m)-(8-m)/2))-full[h]-abs(h)*m/2)
ok&=worst>1e-6;print('part 3: cube, all 255 sets of removed sites, 5 fields: smallest surplus over |h||A|/2 = %.4f'%worst,flush=True)
# electrons on K_{3,3} (degree 3), 4^6 states: 0 empty, 1 up, 2 down, 3 pair.  H/J = -sum(eta*eta + h.c.) - U d - mu N
V=6;E=[(i,3+j) for i in range(3) for j in range(3)];s=(np.arange(4**V)[:,None]//4**np.arange(V))%4;T=sp.csr_matrix((4**V,)*2)
for a,b in E: k=np.nonzero((s[:,a]==3)&(s[:,b]==0))[0];h=sp.csr_matrix((np.ones(len(k)),(k-3*4**a+3*4**b,k)),shape=(4**V,)*2);T=T-h-h.T
pairs=(s==3).sum(1);sing=((s==1)|(s==2)).sum(1);bad=0;cnt=0;brk=0
for U in (0.,.5,2.,-.3,-.8,-1.5,-2.5):
    for h in (-2.8,-2.2,-1.6,-1.,-.4,.1,.7,1.3,1.9,2.6):
        mu=(h-U)/2;low={}
        for m in (0,1):
            w=np.nonzero((sing==0) if m==0 else (sing>0))[0];low[m]=sla.eigsh((T+sp.diags(-U*pairs-mu*(2*pairs+sing))).tocsr()[w][:,w],1,which='SA',tol=1e-10)[0][0]
        if U>=0 or -U<abs(h): cnt+=1;bad+=not low[1]-low[0]>=(U+abs(h))/2-1e-7
        elif low[1]<low[0]-1e-7: brk+=1
ok&=bad==0 and brk>0;print('part 4: electrons on K33: %d points inside the conditions, violations %d; outside the conditions a singly occupied site is favourable at %d points'%(cnt,bad,brk))
print('RESULT exact_tests_v2','OK' if ok else 'FAIL')
