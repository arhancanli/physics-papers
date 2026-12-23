# Random test of Lemmas 4.1, 4.2, 8.2 and of the counts of Section 9 for d/a = 1, m = 3.  usage: slide_lr.py seed count [control]
# minE: smallest energy drop / F;  t1, ring, up, heal, rev: largest numbers of near, merging, fresh, healing hops and ways back of merging hops, divided by F
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lattice_lr import *
st=dict(contours=0,shifted=0,fails=0,minE=9.,t1=0.,ring=0.,up=0.,heal=0.,rev=0.,ringpairs=0,ambiguous=0,phasefail=0,Ffail=0)
s_=m+2
for it in range(CNT):
    n=sample(); B=bad(n)
    if not B: continue
    lab=link(B,m); E0=energy(n-cr[0]); act=active(n); inbad={p for t in B for p in t[:3]}
    for g in range(lab.max()+1):
        T=[t for t,l in zip(B,lab) if l==g]; V={p for t in T for p in t[:3]}; F=sum(t[3]**2 for t in T); D=distmap(V)
        cl,nc=comps(D>j0); ext=cl[0,0]; ph={}; ok=True
        for c in range(1,nc+1):
            q=(cl==c)&(D<=m+1); f=[p for p in range(3) if np.all(n[q]==cr[p][q])]; amb=len(f)>1
            # phase from the triangles, as in the proof: at a site with j0<d<=m all six triangles are good
            z=tuple(np.argwhere((cl==c)&(D==j0+1))[0]); o=z if n[z] else next((z[0]+e[0],z[1]+e[1]) for e in D6 if n[z[0]+e[0],z[1]+e[1]])
            ph[c]=int(col[o]); good=ph[c] in f; st['ambiguous']+=amb; st['phasefail']+=not good; ok&=good
        ps=ph[ext]; n2=np.where((cl==ext)&(D>m+1),n,cr[ps]).astype(np.int8); sh=False
        for c in range(1,nc+1):
            if c==ext: continue
            q=(ps-ph[c])%3; e=((0,0),(1,0),(-1,0))[q]
            if CTRL: e=(-e[0],0)
            for x in map(tuple,np.argwhere((cl==c)&(D>m+1))): n2[x[0]+e[0],x[1]+e[1]]=n[x]; sh|=q>0
        F2=sum(t[3]**2 for t in bad(n2)); F1=sum(t[3]**2 for t in B); st['contours']+=1; st['shifted']+=sh
        st['Ffail']+=(F1-F2!=F)
        ok&=(F1-F2==F)&(6*(int(n.sum())-int(n2.sum()))==sum(t[3] for t in T)); st['fails']+=not ok
        if ok: st['minE']=min(st['minE'],(E0-energy(n2-cr[0]))/F)
        t1=ri=up=0
        for x,y in act:
            if x in V or y in V: t1+=1
            elif min(D[x],D[y])<=m+1:
                if x in inbad or y in inbad: ri+=1
                else: up+=1
        st['t1']=max(st['t1'],t1/F); st['ring']=max(st['ring'],ri/F); st['up']=max(st['up'],up/F)
    if it%6==0 and len(B)<120:           # reverse counts, every hop from n (n plays the role of n^)
        l1=link(B,1); reps=[int(np.flatnonzero(l1==o)[0]) for o in range(l1.max()+1)]; key={(t[:3]):k for k,t in enumerate(B)}; cnt={r:0 for r in reps}; heal={}
        for x,y in act:
            if x not in inbad and y not in inbad: continue
            nn=n.copy(); nn[x]=0; nn[y]=1; B2=bad(nn); S2={p for t in B2 for p in t[:3]}
            if x not in S2 and y not in S2:
                h=lab[[k for k,t in enumerate(B) if x in t[:3] or y in t[:3]][0]]; heal[h]=heal.get(h,0)+1; continue
            L2=link(B2,m); k2={t[:3]:k for k,t in enumerate(B2)}
            for r in reps:
                q=k2.get(B[r][:3])
                if q is None: continue
                V2={p for t,l in zip(B2,L2) if l==L2[q] for p in t[:3]}
                if x in V2 or y in V2: continue
                dd=min(min(gd(x[0]-p[0],x[1]-p[1]),gd(y[0]-p[0],y[1]-p[1])) for p in V2)
                if dd<=m+1 and (x in S2 or y in S2): cnt[r]+=1; st['ringpairs']+=1
        for r in reps:
            Fg=sum(t[3]**2 for t,l in zip(B,lab) if l==lab[r]); st['rev']=max(st['rev'],cnt[r]/Fg)
        for h,c in heal.items(): st['heal']=max(st['heal'],c/sum(t[3]**2 for t,l in zip(B,lab) if l==h))
print("RESULT","control (shift the wrong way)" if CTRL else "slide",{k:(round(float(x),4)) for k,x in st.items()})
print("proved: near <= 6, merging <= %.2f, fresh <= %.2f, healing <= 0.2727, ways back <= 0.5 (all divided by F)"%(4*(m+1)+32/3,s_*s_+16*s_/3-1)); sys.exit(1 if st["fails"] else 0)
