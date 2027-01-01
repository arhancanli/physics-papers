# Second program for windows with two DIFFERENT halves (T_j): candidate of the first program (file with ZUp_m .., made by expand.py) -> exact structure -> cert.check for each half.
# certT.py KIND nA_U nA_L PROCS FILE SIGN(p|m) [CONTROL t]      KIND = T0, T1, T2 (patch of 22 hexagons).   Nothing of the file is trusted: M_U, M_L, l_U, l_L, Z are free numbers of the Lemma.
# K = tT - sE = sum C_kl A_k x B_l >= 0 (k, l = own labels of the open steps of the upper, lower half) follows from
#  (C1) [[M_U, C'],[C'^T, M_L]] >= 0, C' = C - l_U nu^T - nu l_L^T;  (C2) Z > 0;  (C3) for BOTH halves L Z N + N Z L - sum mu V Z V^T > 0;
#  (C4) sum mu V Z V^T is self-adjoint as a map of Z: the set of (mu, +-v) is mapped to itself by the exchange of the two layers (0,j) <-> (j,0), and l is invariant. Checked by comparison of floats.
# M is also invariant under the rotation by pi (checked in cert.check), so 2S_z >= 0 is enough.
import sys,os,hashlib; H_=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H_,os.path.dirname(H_)]
from red import *
import cert
from cert import Words,D3abs,gam
from exactsym import wordinfo,exact,selfadjoint
from smpo import *
P=lambda *a,**b: print(*a,**dict(b,flush=True))
class NetH(cert.Net):                   # cert.Net with a choice of the half (cert.Net itself: upper half)
    def __init__(s,kind,hexes,nA,half):
        s.kind=kind+half; cell,where,cut,w=window(kind,hexes); up=lambda t: (sum(p[1] for p in t)>0)==(half=='U'); cell={t for t in cell if up(t)}; od=order(kind,hexes,cell=cell)
        s.steps=[]; s.legs=[]; s.cell=cell; done=set(); front=[]; nl=0; s.split=None; cu=np.diag([1.,RHO,RHO]); s.fr=[[]]
        for t in od:
            es=ccw_edges(t); modes=['cut' if e in cut else ('recv' if any(x in done for x in where[e] if x!=t) else 'emit') for e in es]; out=[i for i,e in enumerate(es) if len(where[e])==1 and e not in cut]; mp=[]
            for ab in (0,1):
                A=np.einsum('aAbBcC,xaA,ybB,zcC->xyz',D3abs(ab),*[{'emit':EM,'recv':RE,'cut':cu[None]}[m] for m in modes],optimize=True); m_,nf=tri_map(A,es,modes,out,front); mp.append(m_)
            s.steps.append((mp,bool(out))); s.legs+=[es[i] for i in out]; front=nf; done.add(t); nl+=bool(out); s.fr.append(front)
            if nl==nA and s.split is None: s.split=len(s.steps)
        s.n=nl; s.nA=nA; line=[f for f in (w,edge((1,0),(2,0)),edge((2,0),(3,0))) if f in front]; k=len(front); s.nl=k; assert sorted(map(sorted,line))==sorted(map(sorted,front)),front
        s.ncut=sum(e in cut for t in od for e in ccw_edges(t)); s.perm=np.arange(6**k).reshape([6]*k).transpose([front.index(f) for f in line]).ravel()
def small2(c,nl):                       # (C1) for the pair, rounding as in cert.small
    nu1=np.array([1,RHO,0,0,0,0]); nu=np.ones(1)
    for _ in range(nl): nu=np.kron(nu,nu1)
    sgn,t=c['sgn'],c['t']; a,b=c['pair']; T=np.outer(nu1,nu1); C=(t+sgn)*T-sgn*2*RHO*PI
    for _ in range(nl-1): C=np.kron(C,PI)
    m=lambda x:((x['v']*x['mu'])@x['v'].T,(abs(x['v'])*x['mu'])@abs(x['v']).T); (MU,MUb),(ML,MLb)=m(a),m(b); lU,lL=a['l'],b['l']
    Cp=C-np.outer(lU,nu)-np.outer(nu,lL); Cb=abs(C)+(2+2*abs(t))*np.outer(nu,nu)+np.outer(abs(lU),nu)+np.outer(nu,abs(lL)); Big=np.block([[MU,Cp],[Cp.T,ML]]); Eb=gam(500)*np.block([[MUb,Cb],[Cb.T,MLb]]); d=Eb.sum(1)+gam(2000)*abs(np.diag(Big)).max()*len(Big)
    try: np.linalg.cholesky(Big-np.diag(d)); ok=True
    except np.linalg.LinAlgError: ok=False
    return ok,(np.linalg.eigvalsh(Big)[0]-d.max()),nu,None,None
cert.small=small2
def main():
    T0=time.time(); kind,fn,nm=sys.argv[1],sys.argv[5],sys.argv[6]; ctl=float(sys.argv[7]) if len(sys.argv)>7 else None; f=np.load(fn); sgn=-1 if nm=='p' else 1; r=float(f['rc']); nl=int(f['g']); assert r==67/64 and int(f['m'])==1 and int(f['k0'])==0 and str(f['window'])=='L'+kind[1:] and kind[0]=='T'
    P('candidate',os.path.basename(fn),hashlib.sha256(open(fn,'rb').read()).hexdigest()[:20],'window',str(f['window']),'rows',str(f['rows']),'sign',nm,'t of the file %.6f'%float(f['t'+nm]))
    q,h,tr,Pw,sP=wordinfo(nl); O=np.array([[1,r,0,0,0,0],[1,-r,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1.]]); T=np.ones((1,1)); h2=np.zeros(1,int)
    for _ in range(nl): T=np.kron(T,O); h2=(h2[:,None]+np.array([0,2,1,1,1,1])[None]).ravel()
    c_=2.0**(-h2/4); s_=2.0**((nl-1)/2)/(2*r)**(nl-1); pr=[]
    for half in 'UL':
        V=f['V'+half+nm].astype(float)@T; l=f['l'+half+nm].astype(float)@T; M=V.T@V
        if half=='L': M=M[np.ix_(tr,tr)]; l=l[tr]          # words of the lower half are written for the transposed operators
        mu,v,l,Q,lost,dv=exact(M*np.outer(c_,c_)*s_,l*c_*s_,nl,float(os.environ.get('EPS','1e-7'))); pr.append(dict(mu=mu,v=v,l=l,q=Q)); P('  half',half,'part of M without the symmetries %.1e, sum mu v v^T against M %.1e'%(lost,dv))
    tf=float(f['t'+nm]); base=dict(sgn=sgn,t=tf,pair=pr); ok=small2(base,nl)[0]
    if ok: t2=math.ceil((cert.smallest_t(base,nl)+2e-7)*1e6)/1e6; base['t']=t2 if t2<tf and small2(dict(base,t=t2),nl)[0] else math.ceil(tf*1e6)/1e6
    P('  (C1) at the t of the file: %s, t used %.6f'%(ok,base['t']))
    if ctl is not None:                 # false statement: smallest multiple of 1 added to M_U, M_L that makes (C1) true; then (C3) must fail
        P('  CONTROL: (C1) with the same M, l at t = %.6f: %s'%(ctl,small2(dict(base,t=ctl),nl)[0])); k=1e-6; x0=[p['mu'] for p in pr]; base['t']=ctl
        while True:
            for p,x in zip(pr,x0): n2=(p['v']**2).sum(0); p['mu']=x+k/n2.round(12)
            if small2(base,nl)[0]: break
            k*=1.25
        P('  CONTROL: M + %.2e makes (C1) true'%k)
    if not small2(base,nl)[0]: P('RESULT CERTT %s sign %s NOT certified: (C1)'%(kind,nm)); return
    sh=hashlib.sha256()
    for p in pr:
        for x in (p['mu'],p['v'],p['l']): sh.update(np.ascontiguousarray(x).tobytes())
    sh.update(np.array([base['t'],float(sgn)]).tobytes()); sh=sh.hexdigest()[:16]; good=True; nA=dict(U=int(sys.argv[2]),L=int(sys.argv[3])); pool=Pool(int(sys.argv[4]))
    for half,p in zip('UL',pr):
        assert selfadjoint(p,nl); W=Words(NetH(kind,None,nA[half],half)); n=W.net.n; assert W.net.nl==nl; ce=np.mean([np.mean([pos(x) for x in t_],0) for t_ in W.net.cell],0); mid=[np.mean([pos(x) for x in e],0) for e in W.net.legs]; ang=[math.atan2(m[1]-ce[1],m[0]-ce[0]) for m in mid]; od=np.argsort(ang)
        P('  half',half,'triangles',len(W.net.cell),'legs',n,'closed legs',W.net.ncut,'legs in the order of the file',[int(x) for x in od],'smallest difference of the angles %.3f; (C4) exact; %.0fs %.0fMB'%(np.diff(np.sort(ang)).min(),time.time()-T0,rss())); pw=3**np.arange(n)[::-1]; al=np.arange(3**n); dg=(al[:,None]//pw[None])%3; ch=(dg==1).sum(1)-(dg==2).sum(1); del dg
        def Zof(m):
            dig=np.zeros((W.dim[m],n),int)
            for (a,b,p0,(x,y)) in W.blk[m]: dig[p0:p0+x*y]=np.concatenate([np.repeat(W.dA[W.SA[a]],y,0),np.tile(W.dB[W.SB[b]],(x,1))],1)
            sec=np.nonzero(ch==m)[0]; ix=np.searchsorted(sec,dig[:,od]@pw); assert (sec[ix]==dig[:,od]@pw).all(); z=f['Z%s%s_%d'%(half,nm,m)].astype(float); d=2.0**(-.25*(dig==0).sum(1)); return z[np.ix_(ix,ix)]*d[:,None]*d[None]
        c=dict(p,sgn=sgn,t=base['t'],pair=pr); good&=cert.check(W,c,Zof,pool,log=P,stop=True)
        if not good: P('  half',half,'refused'); break
    P('RESULT CERTT %s sign %s %sE/T <= %.6f %s  pair %s  %.0fs %.0fMB'%(kind,nm,'' if sgn>0 else '-',base['t'],'CERTIFIED both halves, all sectors' if good else 'NOT certified',sh,time.time()-T0,rss()))
if __name__=='__main__': main()
