"""Certificate with BOTH halves built from their own geometry (no mirror assumption: the mirror reverses the singlets, factor i^(b-b') on the bonds, a sign for two bonds that turn the same way).
usage: pair.py ROWS WORD ...  (C cut, o bond, x free legs)   env R1 = weights of the other bonds, ROUNDS, V"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from rvb import *
def halves(ns,word):
    m=ns[0]; ks=list(range(-(m//2),m-m//2)); U={v for f in rows_up(ns) for v in face(f)}; L={(x,-y) for x,y in U}
    return U,L,{ek(k) for k,c in zip(ks,word) if c=='C'},[ek(k) for k,c in zip(ks,word) if c=='o']
F=lambda a,b:1-(1-a)/(1+b)
if __name__=='__main__':
    ns=[int(c) for c in sys.argv[1]]; vb=os.environ.get('V')=='1'; lg=lambda *a:print(*a,flush=True)
    for wd in sys.argv[2:]:
        t0=time.time(); i=wd.index('o'); U,L,cut,bonds=halves(ns,wd[:i]+'o'+''.join('C' if c=='o' else c for c in wd[i+1:])); rc=balance(Half(U,cut,bonds,1.)); U,L,cut,bonds=halves(ns,wd); rcs=[rc]+[float(os.environ.get('R1',rc))]*(len(bonds)-1)
        ou=Ops(Half(U,cut,bonds,rc),rcs,log=lg); ow=Ops(Half(L,cut,bonds,rc),rcs,log=lg); ol=ow.transposed()
        if os.environ.get('EXACT','1')=='1': ex=[exact(ou,ow,sg,it=150) for sg in (-1,1)]; lg('   total spin 0 only: E in [-%.5f, %.5f] T'%tuple(ex),'f = %.4f'%F(*ex),'t %.0f rss %d'%(time.time()-t0,rs()))
        r=[edge_t(ou,ol,sg,verbose=vb,rounds=int(os.environ.get('ROUNDS','20'))) for sg in (1,-1)]
        lg('RESULT pair',sys.argv[1],wd,'legs of a half',ou.mul and Half(U,cut,bonds,rc).n,'rc %.4f'%rc,'r1 %s'%os.environ.get('R1','-'),'E in [-%.5f, %.5f] T, limit of the method (%.5f %.5f)'%(r[0][1],r[1][1],r[0][0],r[1][0]),'f <= %.4f (%.4f)'%(F(r[0][1],r[1][1]),F(r[0][0],r[1][0])),'t %.0f rss %d'%(time.time()-t0,rs()))
