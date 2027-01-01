"""Exact check of the replacements in 5.3 (B), (C), (D) of theorem version 3: for all directions of C and all lengths the new plan runs into the old one on the ray named in the text, with the lengths named there. Rays: (direction, edges)."""
U=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]; mv=lambda p,d,t=1:(p[0]+t*U[d%6][0],p[1]+t*U[d%6][1])
def ends(p,rays):
    out=[p]
    for d,L in rays: assert L>=0,(rays,); p=mv(p,d,L); out.append(p)
    return out
def same(a,ra,b,rb):         # both plans: last ray with the same direction, same end point; so from the later of the two corners on they are identical
    return ra[-1][0]==rb[-1][0] and ends(a,ra)[-1]==ends(b,rb)[-1]
n=0
for c in range(6):
    Z=(0,0); T=mv(Z,c)       # corner Z' of C (arrives with direction c, leaves with c-1), tip T'
    for M in range(2,9):
        for P in range(2,9):
            # (B): C arrives at y with direction c; Z_N = y + u_(c+1); N: ray c+3 with M edges, then c+2 with P edges
            y=(5,7); ZN=mv(y,c+1); assert mv(ZN,c+4)==y; y1=mv(y,c+3,M-1); assert same(ZN,[(c+3,M),(c+2,P)],y1,[(c+2,P+1)]) and mv(y1,c+2)==mv(ZN,c+3,M)
            assert mv(mv(y,c+2),c+4)==mv(y,c+3)      # the excluded case d-3 = c'+2: next node of N = node of C before y
            for q in range(1,M):      # ray of C back to its beginning (-q): the node before it or the tip lies on N
                s=mv(y,c+3,q); row={mv(ZN,c+3,t) for t in range(M+1)}; assert mv(s,c+2) in row and mv(s,c+1) in row
            # (C) x = 1, 2, -1 ; L = M edges behind T', next ray P edges
            assert same(T,[(c+1,M),(c,P)],Z,[(c+1,M),(c,P+1)]); assert same(T,[(c+2,M),(c+1,P)],Z,[(c+2,M-1),(c+1,P+1)]); assert same(T,[(c+2,1),(c+1,P)],Z,[(c+1,P+1)]); assert mv(T,c-2)==mv(Z,c-1)
            P0=mv(T,c+2); assert P0==mv(Z,c+1) and mv(P0,c-1)==T and mv(P0,c-2)==Z; P1=mv(P0,c); assert same(P0,[(c-1,M),(c-2,P)],P1,[(c-1,M-1),(c-2,P+1)]); assert mv(P1,(c-3-2)+3)==T and mv(P1,(c-3-1)+3)==mv(P1,c-1)      # c_0 = c-3: node before P_0' = P_0 - u_(c-3) = P_0 + u_c is T' if the older line arrives with c_0 - 2
            # (D) x = -1, 0, 1: Z_N = T' - u_d, d = c+3+x; N: ray d-1 with M edges, then d-2 with P edges
            for x in (-2,-1,0,1,2):
                d=c+3+x; ZN=mv(T,d+3); N=[(d-1,M),(d-2,P)]
                if x==-2: assert ZN==mv(Z,c-1)
                if x==2: assert mv(ZN,d-1)==Z
                if x==-1: assert same(ZN,N,Z,[(c+1,M-1),(c,P+2)])
                if x==0: assert same(ZN,N,Z,[(c+2,M-2),(c+1,P+2)]) and (M>2 or same(ZN,N,Z,[(c+1,P+2)]))
                if x==1:
                    y2=mv(Z,c+3,M-2); assert same(ZN,N,y2,[(c+2,P+1)]); row={mv(ZN,c+3,t) for t in range(M+1)}
                    for q in range(1,M-1): s=mv(Z,c+3,q); assert mv(s,c+2) in row and mv(s,c+1) in row
            n+=1
print('RESULT shiftcheck all identities of 5.3 hold,',n,'cases')
