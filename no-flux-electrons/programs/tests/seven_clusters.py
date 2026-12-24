# Lemma A.1 by brute force: all connected families of sets of one to three neighbours on a ring of six points, 300 random weights.
import numpy as np, itertools
from math import *
rng=np.random.default_rng(3); n=6; worst=0
sets=[frozenset((i+j)%n for j in range(l)) for l in(1,2,3) for i in range(n)]; masks=[sum(1<<i for i in s) for s in sets]; S=len(sets)
# connected families: enumerate subsets of the 12 larger sets; singles decorate
big=range(n,S); fam=[]
for r in range(1,13):
    for F in itertools.combinations(big,r):
        m=[masks[i] for i in F]; c=m[0]; rest=m[1:]; ch=True
        while ch and rest:
            ch=False
            for q in list(rest):
                if q&c: c|=q; rest.remove(q); ch=True
        if not rest: fam.append((F,c))
for trial in range(300):
    k=[10**rng.uniform(-3,-.3),10**rng.uniform(-3,-1),10**rng.uniform(-3,-1.3)]; u=1+rng.random()
    w={i:exp(k[len(sets[i])-1])-1 for i in range(S)}
    ex=(exp(k[0])-1)*u+sum(np.prod([w[i] for i in F])*(u*exp(k[0]))**bin(c).count('1') for F,c in fam if c&1)
    B1=lambda x:2*k[1]*x**2+3*k[2]*x**3; p=0
    for _ in range(2000): 
        p=exp(B1(1))*B1(u*exp(k[0])*(1+p))
        if p>1e3: break
    if p<1e3: worst=max(worst,ex/((exp(k[0])-1)*u+p))
print('Lemma A.1: exact cluster sum / bound, largest of 300 random cases on a ring of six: %.4f (must be <=1); families %d'%(worst,len(fam)))
print('RESULT seven_clusters done')
