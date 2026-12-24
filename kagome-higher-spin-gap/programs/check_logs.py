# check_logs.py : reads the logs of the block certificates with an own list of types. Checks: every type and both fluxes present, the right interval, OK, no word of failure;
# sum over types of (size of the block) x (dimension of the representation) = number of labels; bound for the integers; largest shift, smallest pivot. Then the conditions (C) and (C0) in rational arithmetic.
import re,os,sys
from fractions import Fraction as Q
from math import factorial
L=os.path.join(os.path.dirname(os.path.abspath(__file__)),"logs"); ok=True
def say(c,*t):
    global ok
    ok&=bool(c); print(*t,"OK" if c else "FAIL")
def parts(n,m=None):
    m=n if m is None else m
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
conj=lambda l:[sum(1 for x in l if x>i) for i in range(l[0])] if l else []
def types(d): return [l for p in (0,2,4,6,8) for l in parts(p) if (len(l)<=d//2 if d%2==0 else sum(conj(l)[:2])<=d)]
def dim(d,l):                          # El Samra - King: Sp(d) for even d, O(d) for odd d
    c=conj(l); v=Q(1); s=lambda a,i:a[i] if i<len(a) else 0
    for i in range(len(l)):
        for j in range(l[i]):
            h=l[i]-j+c[j]-i-1
            if d%2==0: r=s(l,i)+s(l,j)-i-j if i>j else i+j+2-s(c,i)-s(c,j)
            else: r=s(l,i)+s(l,j)-i-j-2 if i>=j else i+j-s(c,i)-s(c,j)
            v*=Q(d+r,h)
    assert v.denominator==1 and v>0; return int(v)
IV={6:(9890,10115),7:(9850,10155),8:(9940,10060),9:(9900,10100),10:(9900,10100),11:(9900,10100)}
name=lambda l:",".join(map(str,l)) or "0"
def read(fn): return open(os.path.join(L,fn),errors="replace").read()
bad=re.compile(r"fail|killed|error|not match|nan",re.I); f={}; shift=0; pivot=9e9; cases=0; lo0=9; hi0=0
for d,(lo,hi) in IV.items():
    t=read("blocks_one_d%d.log"%d); size={}; miss=[]; top=0
    for l in types(d):
        for fl in (0,2):
            m=re.search(r"^RESULT d %d lambda %s flux %d size (\d+) ratio in \[%d,%d\]/10000 largest entry (\S+) OK$"%(d,re.escape(name(l)),fl,lo,hi),t,re.M)
            if not m: miss.append((l,fl)); continue
            cases+=1; size.setdefault(l,set()).add(int(m[1])); top=max(top,float(m[2]))
    for m in re.finditer(r"shift (\S+) smallest diagonal \S+ smallest pivot (\S+) positive",t): shift=max(shift,float(m[1])); pivot=min(pivot,float(m[2]))
    n=len(re.findall(r"positive",t)); bound=max((8*d**((24-sum(l))//2)+64*d**((24-sum(l))//2-1))*eval("*".join(str(factorial(c)) for c in conj(l)) or "1") for l in types(d))
    total=sum(max(size[l])*dim(d,l) for l in size); f[d]=1-Q(lo,hi)
    say(not miss and not bad.search(t) and n==4*len(types(d)) and all(len(s)==1 for s in size.values()),"d",d,"types",len(types(d)),"factorisations",n,"interval",[lo/1e4,hi/1e4],"largest block",max(max(s) for s in size.values()))
    say(total==((1+d)**9+(1-d)**9)//2,"   completeness: sum of size x dimension",total)
    say(top<=bound<2**53,"   largest entry %.3g, bound for all partial sums %.3g < 2^53"%(top,bound))
    x=[float(v) for v in re.findall(r"max (\S+) min",t)]; y=[float(v) for v in re.findall(r"min (\S+) largest",t)]; print("   floating extremes %.6f %.6f   f <= %.6f   31 f = %.4f"%(min(y),max(x),f[d],31*f[d])); say(31*f[d]<1,"   31 f < 1")
print("cases",cases,"largest shift %.2g smallest pivot %.3g"%(shift,pivot))
t=read("tile_blocks.log"); say(re.search(r"^RESULT tile runs 578 bad 0 OK$",t,re.M) and sum(len([l for p in range(7) for l in parts(p) if (len(l)<=d//2 if d%2==0 else sum(conj(l)[:2])<=d)]) for d in range(6,16))*2==578,"hexagon, d = 6 to 15, 578 cases")
t=read("overlap_063.log"); say(len(re.findall(r"^RESULT d 2 lambda (?:0|2|4|6|8) flux [02] size \d+ ratio in \[9843,10162\]/10000 largest entry \S+ OK$",t,re.M))==10 and 31*(1-Q(9843,10162))<1,"spin 1/2, overlap 0.63: 31 f = %.4f"%float(31*(1-Q(9843,10162))))
for fn,g in (("norm_one.log","OK"),("norm_two.log","OK"),("geometry_one.log","N = 31 OK"),("geometry_two.log","N = 31 OK"),("strands_tests.log","OK")): t=read(fn); r=[l for l in t.split("\n") if l.startswith("RESULT")]; say(r and all(l.endswith(g) for l in r) and "FAIL" not in t,fn)
t=read("norm_two.log"); eta=lambda a,b:re.search(re.escape(a)+r".*eta = "+b+r", .*: proved$",t,re.M)
say(eta("d = 10, n closed","1/62") and eta("all d >= 12, n closed","1/80") and len(re.findall(r"^d = 10, nothing closed.*eta = 1/14, .*proved$",t,re.M))==8 and eta("d = 11, nothing closed","1/18") and eta("all d >= 12, nothing closed","1/28"),"norm certificates, all values of eta")
g=lambda a,b:2*Q(a,b)/(1+Q(a,b)); f[12]=g(1,80); C0={10:(g(1,14),4),11:(g(1,18),4),12:(g(1,28),2)}
if os.path.exists(os.path.join(L,"blocks_open_d6.log")):
    for d,(lo,hi,K) in {6:(9300,10700,Q(4)),7:(9620,10330,Q(3,2)),8:(9300,10700,Q(4)),9:(9300,10700,Q(4))}.items():
        t=read("blocks_open_d%d.log"%d); n=0
        for l in types(d): n+=len(re.findall(r"^RESULT d %d lambda %s flux \d size \d+ ratio in \[%d,%d\]/10000 largest entry \S+ OK$"%(d,re.escape(name(l)),lo,hi),t,re.M))
        fl=sorted(set(re.findall(r"^RESULT d \d+ lambda \S+ flux (\d)",t,re.M))); say(n==len(types(d))*len(fl) and not bad.search(t) and set(fl)>={"0","1","3","7"},"nothing closed: d",d,"types",len(types(d)),"fluxes",fl); C0[d]=(1-Q(lo,hi),K)
for d,(f0,K) in sorted(C0.items()): say(f0*(31+K)<1+K and f[d]*(31+K)<1,"condition (C0): d",d,"f0 = %.4f K = %s: %.3f < %s and %.4f < 1"%(f0,K,f0*(31+K),1+K,f[d]*(31+K)))
if os.path.exists(os.path.join(L,"blocks_two_d6.log")):
    for d,(lo,hi) in IV.items():
        t=read("blocks_two_d%d.log"%d); n=sum(1 for l in types(d) for fl in (0,1) if re.search(r"^RESULT d %d lambda %s flux %d size \d+ mean diagonal \S+ in \[%s,%s\] OK$"%(d,re.escape(name(l)),fl,re.escape("%g"%(lo/1e4)),re.escape("%g"%(hi/1e4))),t,re.M)); say(n==2*len(types(d)) and not bad.search(t),"program two: d",d,"cases",n)
print("RESULT check_logs","OK" if ok else "FAIL"); sys.exit(not ok)
