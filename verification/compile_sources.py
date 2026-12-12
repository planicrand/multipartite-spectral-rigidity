from pathlib import Path
import concurrent.futures as cf, os, re, subprocess, sys
os.environ.setdefault("LEAN_NUM_THREADS", "1")
jobs = max(1, int(os.environ.get("PROOF_BUILD_JOBS", "3")))
sources={}
for prefix in ('Conjecture20','MultipartiteRigidityLean','UnifiedSpectralRigidityLean'):
 for p in [Path(prefix+'.lean'), *Path(prefix).rglob('*.lean')]:
  sources['.'.join(p.with_suffix('').parts)] = p
deps={n:set(m.group(1) for m in re.finditer(r'^import\s+([\w.]+)',p.read_text(),re.M) if m.group(1) in sources)
 for n,p in sources.items()}
# Build exactly the modules imported by the three public entry points.
reachable=set()
def visit(n):
 if n not in deps or n in reachable: return
 reachable.add(n)
 for dep in deps[n]: visit(dep)
for prefix in ('Conjecture20','MultipartiteRigidityLean','UnifiedSpectralRigidityLean'):
 visit(prefix)
deps={n:ds for n,ds in deps.items() if n in reachable}
out=Path('.lake/build/lib/lean')
def run(n):
 p=sources[n]
 o=out/p.with_suffix('.olean')
 o.parent.mkdir(parents=True,exist_ok=True)
 res=subprocess.run(['lean','-o',str(o),str(p)],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 return n,res.returncode,res.stdout
done=set()
pending=set(deps)
running={}
failed=set()
with cf.ThreadPoolExecutor(jobs) as ex:
 while pending or running:
  ready=sorted(n for n in pending if deps[n] <= done)
  for n in ready[:jobs-len(running)]:
   pending.remove(n)
   running[ex.submit(run,n)]=n
  if not running: break
  results,_=cf.wait(running,return_when=cf.FIRST_COMPLETED)
  for f in results:
   n,status,outcome=f.result()
   del running[f]
   if status: failed.add(n)
   else: done.add(n)
   print(f'[{len(done)}/{len(deps)}] {n}: {"FAIL" if status else "ok"}',flush=True)
   if outcome: print(outcome,flush=True)
if failed or pending:
 print('Failed:',sorted(failed),'Blocked:',sorted(pending),flush=True)
 sys.exit(1)
