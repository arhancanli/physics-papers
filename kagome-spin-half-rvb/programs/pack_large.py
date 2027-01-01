"""Large certificate files: pack_large.py split FILE FOLDER   -> parts of at most 45 MB and FILE.parts (sizes, sha256);  pack_large.py join FOLDER/FILE.parts OUTFILE   -> the file again, checksum tested."""
import sys,os,hashlib
M=45*10**6; h=lambda b:hashlib.sha256(b).hexdigest()
if sys.argv[1]=='split':
    f,d=sys.argv[2:4]; os.makedirs(d,exist_ok=True); n=os.path.basename(f); w=hashlib.sha256(); L=[]; i=0
    with open(f,'rb') as s:
        while True:
            b=s.read(M)
            if not b: break
            w.update(b); p='%s.%03d'%(n,i); open(os.path.join(d,p),'wb').write(b); L.append('%s %d %s'%(p,len(b),h(b))); i+=1
    open(os.path.join(d,n+'.parts'),'w').write('\n'.join(['whole %s %d %s'%(n,os.path.getsize(f),w.hexdigest())]+L)+'\n'); print('RESULT split',n,'into',i,'parts, sha256',w.hexdigest())
else:
    m,out=sys.argv[2:4]; d=os.path.dirname(os.path.abspath(m)); L=[l.split() for l in open(m) if l.strip()]; w=hashlib.sha256()
    with open(out,'wb') as t:
        for p,n,s in L[1:]:
            b=open(os.path.join(d,p),'rb').read(); assert len(b)==int(n) and h(b)==s,('bad part',p); t.write(b); w.update(b)
    ok=w.hexdigest()==L[0][3]; print('RESULT join',L[0][1],'sha256','agrees' if ok else 'DOES NOT AGREE'); sys.exit(not ok)
