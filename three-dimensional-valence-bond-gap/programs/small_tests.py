#!/usr/bin/env python3
"""Tests, not part of the proof. (1) Exact angles c(X,Y) for two trees with four vertices, with exact chain spaces, against the bound of the paper.
(2) Mean loop weights for rings of 4, 5 and 6 vertices by brute force against 4 z^n. Floating point, up to 400 MB."""
import itertools, math, sys
import numpy as np
S = np.array([[0,1.],[-1,0]])/math.sqrt(2)
def root(l):
    """square root of the Gram matrix of the pattern vectors of one chain: odd l: (pattern, spin of the used end); even l: 0 or (spin, spin)"""
    t = 2**(-(l-1)/2)
    if l%2: M = np.kron([[1,t],[t,1]],np.eye(2))
    else: M = np.eye(5); v = math.sqrt(2)*t*S.reshape(-1); M[0,1:] = v; M[1:,0] = v
    w,U = np.linalg.eigh(M); return U@np.diag(np.sqrt(w))@U.T
def space(l, chains, verts):
    """orthonormal basis of ran V for the region verts; chains = list of (end, end); an end not in verts is an outer end"""
    d = 4 if l%2 else 5; n = len(chains); lab = {}
    used = lambda x,i,s: x[i]==s if l%2 else x[i]==1
    for x in itertools.product((0,1),repeat=n):
        at = {v:[(i,s) for i,c in enumerate(chains) for s in (0,1) if c[s]==v and used(x,i,s)] for v in verts}
        if any(len(a) not in (0,2) for a in at.values()): continue
        pairs = [a for a in at.values() if a]; free = [(i,s) for i,c in enumerate(chains) for s in (0,1) if c[s] not in verts and used(x,i,s)]
        legs = tuple(x[i] for i,c in enumerate(chains) if not(c[0] in verts and c[1] in verts))
        for f in itertools.product((0,1),repeat=len(free)):
            F = lab.setdefault((legs,f),np.zeros((d,)*n,dtype=np.float32))
            for z in itertools.product((0,1),repeat=len(pairs)):
                sp = dict(zip(free,f)); a = 1.
                for (p,q),u in zip(pairs,z): sp[p] = u; sp[q] = 1-u; a *= S[u,1-u]
                F[tuple(2*x[i]+sp[(i,x[i])] if l%2 else (0 if x[i]==0 else 1+2*sp[(i,0)]+sp[(i,1)]) for i in range(n))] += a
    r = root(l).astype(np.float32); B = np.zeros((d**n,len(lab)),dtype=np.float32); m = np.array([sum(1-2*u for u in f) for _,f in lab])
    for k,key in enumerate(list(lab)):
        F = lab.pop(key)
        for i in range(n): F = np.moveaxis(np.tensordot(r,F,axes=(1,i)),0,i)
        B[:,k] = F.reshape(-1)
    for q in sorted(set(m)):                   # orthonormalise within each value m of the third spin component
        j = np.flatnonzero(m==q); C = B[:,j]; w,U = np.linalg.eigh((C.T@C).astype(float)); assert w[0]>0.05
        B[:,j] = C@(U/np.sqrt(w)).astype(np.float32)
    return B, m
def angle(l, onlyX, common, onlyY, X, Y):
    d = 4 if l%2 else 5; a,b,c = d**len(onlyX),d**len(common),d**len(onlyY)
    A,mp = space(l,onlyX+common,X); B,mq = space(l,common+onlyY,Y); p,q = len(mp),len(mq)
    T = np.tensordot(A.reshape(a,b,p),B.reshape(b,c,q),axes=(1,0)); del A,B        # axes: x, p, y, q
    one = np.array([1,-1,1,-1]) if l%2 else np.array([0,2,0,0,-2])                  # third spin component of the basis states of a chain
    two = (one[:,None]+one[None,:]).reshape(-1); sv = []
    row = (mp[:,None]+two[None,:]).reshape(-1); col = (two[:,None]+mq[None,:]).reshape(-1)
    for m in sorted(set(row)):
        i,j = np.flatnonzero(row==m),np.flatnonzero(col==m)
        if len(i) and len(j): sv.append(np.linalg.svd(T[(j//q)[None,:],(i//c)[:,None],(i%c)[:,None],(j%q)[None,:]].astype(float),compute_uv=False))
    s = np.sort(np.concatenate(sv))[::-1]; k = int((s>1-1e-3).sum()); return k,float(s[k])
def bound(l, tree):
    t = 2**(-(l-1)/2); h = 1/(1-t*t); a2 = t**3/math.sqrt(2); kap = .5*math.sqrt((1+(t*t if l%2 else 2*t*t))*h)
    sig = 4*a2*h*h if tree==1 else kap*t*t+4*a2*h      # tree 1: kinds A and C; tree 2: kinds M and A; all strands count as "neither"
    e = math.exp(sig)-1; return (e+e*e/(1-e))/(1-e) if e<1 else float('inf')
ok = True
for l in [int(x) for x in (sys.argv[1:] or (3,4,5,6,7))]:
    for tree in (1,2):
        if tree==1: oX,co,oY = [('o1','a'),('o2','a')],[('a',2),('o3',2),(2,3),(3,'o4'),(3,'c')],[('c','o5'),('c','o6')]
        else:       oX,co,oY = [('o1','a'),('o2','a')],[('a',2),(2,3),('o3',3),(3,'o4'),(2,'c')],[('c','o5'),('c','o6')]
        k,c = angle(l,oX,co,oY,('a',2,3),(2,3,'c')); b = bound(l,tree); ok = ok and c<b
        print("l=%d tree %d: common range %d, exact angle %.6f, bound %.6f, t^2/2 = %.6f"%(l,tree,k,c,b,2.**(-l)))
print("every exact angle is below its bound:", ok)
e = np.array([[0,1.],[-1,0]])
for n in (4,5,6):
    for l in (3,4):
        t = 2**(-(l-1)/2); w = np.zeros((2,)*n)
        for x in itertools.product((0,1),repeat=n):
            M = np.eye(2)
            for i in range(n):                 # chain i, then the vertex between chain i and i+1; bit 1: used at the end (l odd: head) of the chain
                u = x[i]; v = 1-x[(i+1)%n] if l%2 else x[(i+1)%n]
                M = M@np.linalg.matrix_power(e/math.sqrt(2),l-1)@(e/math.sqrt(2) if u==v else np.eye(2)/2)
            w[x] = np.trace(M)
        for a in range(n): w = np.stack([w.take(0,a)+w.take(1,a),w.take(0,a)-w.take(1,a)],a)/2
        z = math.sqrt(3)/4*t; print("ring of %d, l=%d: largest mean weight with a character %.8f, bound 4 z^n = %.8f"%(n,l,abs(w).max(),4*z**n)); ok = ok and abs(w).max()<=4*z**n*(1+1e-12)
print("RESULT all tests passed:", ok)
