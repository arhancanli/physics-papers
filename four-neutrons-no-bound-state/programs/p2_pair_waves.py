# Program 2, pair inequality, part 3: remaining partial waves pointwise, eps(L+1/2)^2/r^2+V>0. own polynomials in J (mpmath intervals)
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from p2_pair_count import *
iv.prec=80; ep=dec('0.05')
def radial(S,a,b): # hull of the radial functions on [a,b] (times 1/h2m)
    c=I(a)/2+I(b)/2; out={}
    def fun(r):
        ri=inv(r); g=1-ex(-(r*r)*dec('2.1')); yt=lambda m:(lambda y,z:(y*g,(y+3*y*z+3*(y*z)*z)*(g*g)))(ex(-(r*m))*(ri*(1/m)),ri*(1/m)); y0,t0=yt(m0); _,tb=yt(mb); tt=tb*tb; w=inv(1+ex((r+(-dec('0.5')))*5)); x=r*mb; f=lambda k:(tt*P[k][0]+(x*P[k][2]+x*x*P[k][3]+P[k][1])*w)*(1/h2m); o={k:f(k) for k in P if k[1]==str(S)}; o['y']=y0*(fope/h2m); o['t']=t0*(fope/h2m)
        if MAG: q_=magn(r,ri); o['y']=o['y']+q_[0]; o['t']=o['t']+q_[1]
        return o
    m=fun(J2(c,I(1),I(0))); R=fun(J2(I([a,b]),I(1),I(0))); H=I([a,b])-c; return {k:m[k].v+m[k].d*H+R[k].e*H*H/2 for k in m}
def tests(a,b):
    r2=I([a,b])**2; o=radial(0,a,b); res=[]; A=-3*o['y']+o['c0']
    res+=[ep*I(81)/4+r2*(A+20*o['l0']), 22*(ep+r2*o['l0'])] # L=4, and growth per unit of L(L+1) from L=4 to 6
    o=radial(1,a,b); base=o['y']+o['c1']; ten=o['t']+o['t1']; X=base+2*ten-o['b1']+o['q1']; res+=[ep*9/4+r2*(X+2*o['l1']),ep*49/4+r2*(X+12*o['l1']),ep+r2*o['l1']]
    # J=8+j. a(J)=ep(J-1/2)^2+r2[base+J(J-1)l+(J-1)b+(J-1)^2 q - 2(J-1)/(2J+1) ten], b(J)=ep(J+3/2)^2+r2[base+(J+1)(J+2)l-(J+2)b+(J+2)^2 q-2(J+2)/(2J+1) ten]; off=6 sqrt(J(J+1))/(2J+1) ten r2, off^2<= 9 ten^2 r2^2
    l,b_,q=o['l1'],o['b1'],o['q1']; K=ep+r2*(l+q)
    # 2(J-1)/(2J+1) in [14/17,1], 2(J+2)/(2J+1) in [1,20/17]
    ca=[ep*I(225)/4+r2*(base+56*l+7*b_+49*q-I([I(14).a/17,1])*ten),ep*15+r2*(15*l+b_+14*q),K]; cb=[ep*I(361)/4+r2*(base+90*l-10*b_+100*q-I([1,(I(20)/17).b])*ten),ep*19+r2*(19*l-b_+20*q),K]
    pr=[sum(ca[i]*cb[k-i] for i in range(3) if 0<=k-i<3) for k in range(5)]; pr[0]-=9*ten*ten*r2*r2; return res+ca+pr
st=[]; e=0.002
while e<40: st.append((e,e*1.01)); e*=1.01
st=st[::-1]; bad=[]; n=0
while st:
    a,b=st.pop(); n+=1
    if min(lo(x) for x in tests(a,b))<=0:
        if b-a<1e-5: bad.append((a,b,[lo(x) for x in tests(a,b)])); break
        st+=[((a+b)/2,b),(a,(a+b)/2)]
# (0,.002]: V>0 there for the first waves (function first) ; for large J the bracket is ep*J^2+r^2*(...) with r^2<=4e-4
r=.002; big=sum(abs(z) for k in P for z in P[k][1:3])/h2m*I('0.000004'); print('boxes',n,'failed',bad[:1],'r^2 |V|/J^2 near 0 below',up(big)); o0,o1=radial(0,e/1.01,e),radial(1,e/1.01,e); tail=100*e*e*max(up(abs(z)) for o in (o0,o1) for z in o.values()); bad=bad or ([] if tail<.02 else ['tail']); print('tail beyond r=%.1f: 100 r^2 max|radial function| = %.1e < .02'%(e/1.01,tail),'magnetic term',MAG)
print('SECOND PROGRAM, HIGH WAVES','PASSED' if not bad and up(big)*1.5<.05*.8 else 'CHECK')
