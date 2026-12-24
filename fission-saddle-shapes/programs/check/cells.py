# cells with exact dyadic ends k/256 and N+1 Chebyshev-Lobatto nodes x0+D cos(j pi/N); neighbouring cells share the node (and the surface) at the common end
# usage: cells.py FOLDER : writes FOLDER/cell_XX.json, FOLDER/spec/NAME.json
import sys,os,json; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from flint import arb,ctx
ctx.prec=420; ST=lambda a: [str(v) for v in a.mid().man_exp()]
EDGE=[179,183,188,194,200,208,216,224,232,240,244]
def par(k):   # K, M, dU by the lower end of x (times 256); the start family has the SAME cut (26) everywhere, otherwise the parametrisation jumps between nodes
    return (64,100,90,26) if k<187 else (58,84,86,26) if k<194 else (52,68,80,26) if k<204 else (48,60,76,26) if k<216 else (44,50,70,26) if k<232 else (40,44,64,26)
def cells():
    out=[]; names={}
    for i,(a,b) in enumerate(zip(EDGE,EDGE[1:])):
        N=12; x0=arb(a+b)/512; D=arb(b-a)/512; nd=[]
        for j in range(N+1):
            x=(x0+D*(arb.pi()*j/N).cos()).mid() if j not in (0,N//2,N) else (x0+D if j==0 else x0 if j==N//2 else x0-D); nm='x%.9f'%float(x); nd.append(nm)
            if nm not in names: K,M,dU,cut=par(min(a,int(float(x)*256+1e-9))); M=120 if float(x)<.7035 else M; names[nm]=dict(name=nm,x=ST(x),K=K,M=M,Np=int(1.37*M)+2,cf=1.1,cut=cut,dU=dU,L0=40,Ls=6,lam0=0.5)
        out.append(dict(id='%02d'%i,a=a,b=b,N=N,x0=ST(x0),D=ST(D),nodes=nd))
    return out,names
if __name__=='__main__':
    F=sys.argv[1]; os.makedirs(os.path.join(F,'spec'),exist_ok=True); c,n=cells()
    for q in c: json.dump(q,open(os.path.join(F,'cell_%s.json'%q['id']),'w'))
    for k,v in n.items(): json.dump(v,open(os.path.join(F,'spec',k+'.json'),'w'))
    print(len(c),'cells',len(n),'nodes',[(q['id'],q['a']/256,q['b']/256) for q in c])
