"""half cells of the windows S and T_j for patch ROWS; faces (i,J) of rvb.py: i=2a+b-1 (odd m) , J=b with F=(0,0) left end of e_0"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from pair import *
DR=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
fc=lambda p:(2*p[0]+p[1]-1,p[1])
def common(f,g): a=[v for v in face(f) if v in face(g)]; return edge(*a) if len(a)==2 else None
def lin(p,k,n=9): return {common(fc((p[0]+i*DR[k][0],p[1]+i*DR[k][1])),fc((p[0]+(i+1)*DR[k][0],p[1]+(i+1)*DR[k][1]))) for i in range(n)}
def window(ns,g,name,gap=0,k0=None):
    import rvb; far=3*len(ns)+2; sfx=name.split('^')[1] if '^' in name else ''; name=name.split('^')[0]; assert sfx in ('','u','d','ud'); rvb.INNER[0]=lambda v,u:('u' in sfx and v[1]==far and u[1]==far+2) or ('d' in sfx and v[1]==-far and u[1]==-far-2)      # '^u', '^d': far row above / below the line with inner labels
    k0=int(os.environ.get('K0','0')) if k0 is None else k0      # number of the first step of the block on the line; 0 = middle of the patch (union patches of pairs: -1)
    """returns VU, VL (vertices), cut, bonds; name 'S' or 'Lj' (base line 120/-60 through F_j). gap: that many edges of the upper end of the line inside the patch are left as free legs"""
    free=set(); m=ns[0]; fup=rows_up(ns); Q=set(fup)|{(a,-b) for a,b in fup}|{(2*k+1,0) for k in range(-(m//2),m-m//2-1)}; V={v for f in Q for v in face(f)}
    ks=list(range(-(m//2),m-m//2)); bonds=[ek(k) for k in ks if k>=k0][:g]; ahead=[ek(k) for k in ks if k>=k0][g:]
    assert name=='S' or (name[0] in 'LTW' and name[1] in '0123'),name
    if name=='S': cut=lin((k0,0),3)
    elif name[0]=='W': j=int(name[1]); p=(k0-j,0); cut=(lin((k0,0),3,j) if j else set())|lin(p,1,3)|lin(p,5,3)      # wedge: lines at 60 degrees on both sides of w
    else:
        j=int(name[1]); p=(k0-j,0); cut=(lin((k0,0),3,j) if j else set())|lin(p,2,3)|lin(p,5,3); fwd=[common(fc((p[0]+i*DR[5][0],p[1]+i*DR[5][1])),fc((p[0]+(i+1)*DR[5][0],p[1]+(i+1)*DR[5][1]))) for i in range(9)]
        bwd=[common(fc((p[0]+i*DR[2][0],p[1]+i*DR[2][1])),fc((p[0]+(i+1)*DR[2][0],p[1]+(i+1)*DR[2][1]))) for i in range(9)]
        if len(name)>3: free=set({'s':fwd,'b':bwd}[name[2]][int(name[3]):3])     # L0b2: the same on the 120 degree side
        if 0: free=set(fwd[int(name[3]):])     # 'L0s2': the forward part of the base line is cut only for 2 edges, the rest are free legs of the wedge

    cut=set(cut)|set(ahead)
    def comp(v):
        D={v}; st=[v]
        while st:
            x=st.pop()
            for u in nbs(x):
                if u in V and u not in D and edge(u,x) not in cut and edge(u,x) not in bonds: D.add(u); st.append(u)
        return D
    return comp((2*k0,1)),comp((2*k0,-1)),cut-free,bonds
def legs(V,cut,bonds): return sum(1 for v in V for u in nbs(v) if u not in V and edge(u,v) not in cut and edge(u,v) not in bonds)
if __name__=='__main__':
    for r,g in (('54',3),('54',2),('43',2),('4',2),('3',2),('32',2),('3',1)):
        ns=[int(c) for c in r]
        for nm in ('S','L0','L1','L2','L0s2','L0s1','L0s0','L1s2','L1s1','L2s2'):
            U,L,cut,bonds=window(ns,g,nm); print(r,'bonds',g,nm,'U: vertices',len(U),'legs',legs(U,cut,bonds),'| L: vertices',len(L),'legs',legs(L,cut,bonds),'| cut edges at U',sum(1 for v in U for u in nbs(v) if edge(u,v) in cut))
