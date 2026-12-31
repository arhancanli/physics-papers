"""Runs all jobs of programs/jobs.txt (the complete computation), several at a time; finished jobs are skipped when the command is given again.
usage: run_jobs.py JOBS LOGS DATA PYTHON THREADS [ROW]    (ROW: only the jobs whose folder contains this text, for example program2/core/C4)
Columns of JOBS, separated by tabs: name, folder below LOGS, names of the jobs that must be finished before (or -), expected last line (regular expression), command. In the command $P1, $P2, $D, $OUT stand for programs/program1, programs/program2, DATA and the folder of the job."""
import sys, os, re, subprocess, time, threading
J,L,D,PY,N=sys.argv[1:6]; ROW=sys.argv[6] if len(sys.argv)>6 else ""; H=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); L=os.path.abspath(L); D=os.path.abspath(D); jobs=[l.rstrip("\n").split("\t") for l in open(J) if l.strip() and l[0]!="#"]; jobs=[j for j in jobs if ROW in j[1]]
lock=threading.Lock(); state={}; env=dict(os.environ,OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1",VECLIB_MAXIMUM_THREADS="1",PYTHONDONTWRITEBYTECODE="1",PYTHONPATH=H+"/program1:"+H+"/program2")
def work():
    while True:
        with lock:
            if all(j[0] in state for j in jobs): return
            if any(v=="FAIL" for v in state.values()) and all(state.get(j[0])!=None or any(state.get(a)=="FAIL" for a in j[2].split(",")) for j in jobs): return
            r=[j for j in jobs if j[0] not in state and all(a=="-" or state.get(a)=="PASS" for a in j[2].split(","))]; job=r[0] if r else None
            if job: state[job[0]]="run"
        if not job: time.sleep(2); continue
        name,folder,_,last,cmd=job; out="%s/%s/%s"%(L,folder,name); os.makedirs(out,exist_ok=True); log=out+"/output.txt"
        done=os.path.exists(log) and re.search(last,open(log).read(),re.M); t=time.time()
        if not done:
            c=cmd.replace("$P1",H+"/program1").replace("$P2",H+"/program2").replace("$D",D).replace("$OUT",out).split(); c=[PY,"-B"]+c
            with open(log,"w") as g: subprocess.run(c,stdout=g,stderr=subprocess.STDOUT,env=env,cwd=out)
            done=re.search(last,open(log).read(),re.M)
        with lock: state[name]="PASS" if done else "FAIL"; print("%-8s %-28s %6.0f s %s"%(name,folder,time.time()-t,state[name]),flush=True)
T=[threading.Thread(target=work) for _ in range(int(N))]; [t.start() for t in T]; [t.join() for t in T]
bad=[j[0] for j in jobs if state.get(j[0])!="PASS"]; print("RESULT jobs: %d of %d passed%s: %s"%(len(jobs)-len(bad),len(jobs),", not passed: "+" ".join(bad) if bad else "","FAIL" if bad else "PASS")); sys.exit(bool(bad))
