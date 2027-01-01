"""lemma3s.py WEIGHTFILE... : inequality (f') of repair V1 (theorem version 4, section 1a) for weights of the version 3 format (96 numbers, no marks); cost tables of lemma3b.py. The other inequalities: lemma3b.py."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from lemma3b import table
for fn in sys.argv[1:]:
    R,I,C,CI,tip=table(fn); inf=10**15; M_=range(2,17); m=lambda L:min(R(0,L),C(L),R(1,L) if L>1 else inf); mi=lambda L:min(I(0,L),CI(L),I(1,L) if L>1 else inf); one=min(R(0,1),C(1))
    E=max(0,max(R(0,L-i)+R(1,M+i)-R(0,L)-R(1,M) for L in range(2,21) for i in range(1,L) for M in M_))
    v=min([m(L+j)+E-R(0,1)-R(1,L-1) for L in range(3,21) for j in range(2,7)]+[mi(L+j)+E-R(0,1)-I(1,L-1) for L in range(4,21) for j in range(2,7)]+[one+R(1,L+j)+E-R(0,1)-R(1,L-1) for L in range(3,20) for j in (0,1)]+[one+I(1,L+j)+E-R(0,1)-I(1,L-1) for L in range(4,20) for j in (0,1)])
    print("RESULT lemma3s (f')",fn.split('/')[-1],v,v>=0)
