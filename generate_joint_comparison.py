import sympy as S
from math import comb
"""Symbolic checks for v0.5. Exact rational arithmetic; not a proof of stability."""
import sympy as S
x,r,n,s,t,y=S.symbols('x r n s t y')
R=(r-1)*n
A=x*x+(n-1)*x-(n-1)
B=x**3+(1-(r-2)*n)*x*x+(1-(r-1)*n*n-(r-2)*n)*x-(r-1)*n*(n-1)
H=x**3-(r-2)*n*x*x-(n-1)*((r-1)*n+1)*x+(r-2)*n*(n-1)
I=(x+n)**3-r*n*(x+n)**2+x+n*(r-1)
Z=x*x-(r-2)*n*x-(n-1)*(r-1)*n
U=x**3-(r-2)*n*x*x-((r-1)*n*n+n-1)*x-r*n*(n-1)
plusQ=S.Matrix([[1,0,(r-1)*n],[0,0,(r-1)*n],[2,n-2,(r-2)*n]])
E=plusQ.charpoly(x).as_expr()
for p,Q in [(I,[[0,n+1,(r-2)*n],[n-1,0,(r-2)*n],[n-1,n+1,(r-3)*n]]),(Z,[[0,(r-1)*n],[n-1,(r-2)*n]]),(U,[[0,(r-1)*n,1],[n-1,(r-2)*n,1],[n-1,(r-1)*n,0]])]:
    assert S.expand(S.Matrix(Q).charpoly(x).as_expr()-p)==0
print('New quotient identities: passed')
# center, y0, derivative s, derivative t, target (for squared distance)
rows={
'H':(H,[(1,0,-1,-1,0),(-n,0,0,1,-n),(R-1,0,1,0,R)]),
'A':(A,[(1,0,0,-1,0),(-n,0,0,1,-n)]),
'B':(B,[(-1,0,0,1,0),(-n,0,0,-1,-n),(R,0,0,0,R)]),
'E+':(E,[(1,0,0,-2,0),(-n,0,0,2,-n),(R,0,0,0,R)]),
'I':(I,[(-n,1,-1,0,-n),(-n,-1,1,0,-n),(R,0,0,0,R)]),
'Z':(Z,[(-n,1,-1,0,-n),(R,-1,1,0,R)]),
'U':(U,[(-1,0,-1,0,0),(-n,1,-1,0,-n),(R,0,2,0,R)])}

M=1000000; K=64
# Bernstein coefficients on rectangle, with positive scalar factors omitted. Nonnegative coefficient => sign.
def bern(p):
 p=S.Poly(S.expand(p),s,t); a,b=p.degree(s),p.degree(t)
 if p.is_zero:return []
 out=[]
 for i in range(a+1):
  for j in range(b+1):
   c=sum(v*S.Rational(comb(a-u,i-u)*comb(b-w,j-w),M**(u+w)) for (u,w),v in p.terms() if u<=i and w<=j)
   if c:out.append((i,j,c))
 return out
branches=[]
normalizations={}
for name,(p,rr) in rows.items():
 for k,(center,y0,ds,dt,target) in enumerate(rr):
  f0=S.Poly(S.expand(s**3*t**3*p.subs(x,center+y).subs({r:1/s,n:1/t})),s,t)
  ms=min(i[0] for i,_ in f0.terms()); mt=min(i[1] for i,_ in f0.terms()); f=S.cancel(f0.as_expr()/s**ms/t**mt)
  at={s:0,t:0,y:y0}; fy=f.diff(y).subs(at)
  dss=-(f.diff(s,2)+2*ds*f.diff(s,y)+ds**2*f.diff(y,2)).subs(at)/fy
  dst=-(f.diff(s,t)+ds*f.diff(t,y)+dt*f.diff(s,y)+ds*dt*f.diff(y,2)).subs(at)/fy
  dtt=-(f.diff(t,2)+2*dt*f.diff(t,y)+dt**2*f.diff(y,2)).subs(at)/fy
  P=y0+ds*s+dt*t+dss*s*s/2+dst*s*t+dtt*t*t/2
  normalizations[(name,k)]=(center,target,3-ms,3-mt)
  if name in ('A','B','E+'):
   e=K*t**2*(s+t) if k==0 else K*t*(s+t)**2
  else:e=K*(s+t)**3
  # Instead of Bernstein of full high-degree expression, use dominance of negative coefficients with positive low degree.
  for sign in [-1,1]:
   pp=S.Poly(S.expand(sign*S.sign(fy)*f.subs(y,P+sign*e)),s,t)
   # assign each negative monomial to an existing positive divisor
   terms=dict(pp.terms()); pos={ij:c for ij,c in terms.items() if c>0}; alloc={ij:[] for ij in pos}; fail=False
   for (i,j),c in terms.items():
    if c>=0:continue
    ds2=[(a,b) for a,b in pos if a<=i and b<=j and (a,b)!=(i,j)]
    if not ds2:fail=True; print('no divisor',name,k,sign,i,j,c); break
    a,b=min(ds2,key=lambda ab:(sum(ab),-pos[ab]))
    alloc[a,b].append((i-a,j-b,-c))
   if fail:raise SystemExit(1)
   for ij,aa in alloc.items():
    if pos[ij]-sum(c/S.Integer(M)**(i+j) for i,j,c in aa)<=0:
     print('bad budget',name,k,sign,ij,pos[ij],aa);raise SystemExit(1)
   print(name,k,sign,'terms',len(terms),'groups',len(pos))
   branches.append((name,k,center-target,f,P,S.expand(e),sign,S.sign(fy),pos,alloc))
print('ALL PASS')
# costs and explicit error polynomials
Pcost={}; errors={}
for name,k,ct,f,P,e,sign,orient,pos,alloc in branches:
 if sign!=1:continue
 dev=S.expand(ct+P)
 bnd=2 if dev.subs({s:0,t:0})!=0 else (4*t if name in ('A','B','E+') else 4*(s+t))
 Pcost[name]=Pcost.get(name,0)+dev**2
 errors[name]=errors.get(name,0)+e*(2*bnd+e)
Pcost['E+']+=1
Pcost['E-']=Pcost['A']+Pcost['B']; errors['E-']=errors['A']+errors['B']

def certpoly(expr, label, bounds=(M,M)):
 pp=S.Poly(S.expand(expr),s,t); terms=dict(pp.terms()); pos={ij:c for ij,c in terms.items() if c>0}; alloc={ij:[] for ij in pos}
 for (i,j),c in terms.items():
  if c>=0:continue
  ds2=[(a,b) for a,b in pos if a<=i and b<=j]
  if not ds2:raise ValueError((label,'no divisor',i,j,c))
  a,b=min(ds2,key=lambda ab:(sum(ab),-pos[ab]));alloc[a,b].append((i-a,j-b,-c))
 for ij,aa in alloc.items():
  if pos[ij]-sum(c/S.Integer(bounds[0])**i/S.Integer(bounds[1])**j for i,j,c in aa)<=0:raise ValueError((label,'bad budget',ij))
 print(label,'PASS',len(terms),'terms');return pos,alloc
comparisons=[]
for J in ['I','Z','U']:
 p=S.expand(Pcost[J]-Pcost['H']-errors[J]-errors['H']);comparisons.append((J+'_H',p,*certpoly(p,J+'_H')))
p=S.expand(Pcost['E+']-Pcost['E-']-errors['E+']-errors['E-']);comparisons.append(('plus_minus',p,*certpoly(p,'plus_minus')))
D=S.expand(Pcost['H']-Pcost['E-']); D2=2*t-4*s+8*s*t-2*s*s
assert all(sum(ij)>=3 for ij,v in S.Poly(D-D2,s,t).terms() if v)
# bound the absolute cubic residual using a coefficient majorant, positive certificates
for sign in [-1,1]:
 p=S.expand(2000*(s+t)**3+sign*(D-D2)-errors['H']-errors['E-']);comparisons.append(('transition_'+str(sign).replace('-','neg'),p,*certpoly(p,'transition_'+str(sign))))
print('all comparison certificates passed')

# Emit a Lean proof of each sign certificate. The numeric bounds used in
# the proof are exact rational arithmetic, not a numerical root solver.
from pathlib import Path
import json

def num(v):
 v=S.Rational(v)
 return str(v.p) if v.q==1 else f'(({v.p}:ℝ)/{v.q})'

def mon(i,j):
 return f'(s^{i} * t^{j})'

def expr(p):
 p=S.Poly(S.expand(p),s,t)
 return ' + '.join(f'({num(v)}) * {mon(i,j)}' for (i,j),v in p.terms()) if not p.is_zero else '0'

def fexpr(p):
 p=S.Poly(S.expand(p),s,t,y)
 return ' + '.join(f'({num(v)}) * (s^{i} * t^{j} * y^{k})' for (i,j,k),v in p.terms())

def label(name,k):return name.replace('E+','Plus').replace('E-','Minus')+str(k)

lines=['import Mathlib.Data.Real.Basic','import Mathlib.Tactic.Linarith','import Mathlib.Tactic.NormNum','import Mathlib.Tactic.Positivity','import Mathlib.Tactic.Ring','import Mathlib.Tactic.FieldSimp','','/-! Generated exact rational polynomial certificates. All sign proofs use','coefficient domination on a fixed rectangle. This is an alternative to','the analytic implicit function theorem in manuscript §10. -/','namespace UnifiedSpectralRigidityLean.V05','noncomputable section','set_option maxHeartbeats 3000000','set_option maxRecDepth 4096','','def jointSmall : ℝ := 1/1000000','','private theorem monomial_bound {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)', '    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) (i j : ℕ) :', '    s^i*t^j ≤ jointSmall^(i+j) := by', '  rw [pow_add]', '  exact mul_le_mul (pow_le_pow_left₀ hs hS i) (pow_le_pow_left₀ ht hT j)', '    (pow_nonneg ht _) (pow_nonneg (by norm_num [jointSmall]) _)','']
audits=[]

# Define branch polynomials and approximations, without introducing axioms.
seen=set(); data={}
for name,k,ct,f,P,e,sign,orient,pos,alloc in branches:
 L=label(name,k)
 if L not in seen:
  seen.add(L);data[L]=(name,k,ct,f,P,e,orient)
  lines += [f'def branchF_{L} (s t y : ℝ) : ℝ := {fexpr(f)}', f'def branchP_{L} (s t : ℝ) : ℝ := {expr(P)}', f'def branchE_{L} (s t : ℝ) : ℝ := {expr(e)}','']

def proof(name,goal,pos,alloc,unfolds=()):
 lines.extend([f'theorem {name} {{s t : ℝ}} (hs : 0 < s) (ht : 0 < t)',f'    (hS : s ≤ jointSmall) (hT : t ≤ jointSmall) : 0 < {goal} := by'])
 # Each positive monomial factors an explicitly positive residual group.
 groups=[]; gnames=[]
 for idx,(ij,c) in enumerate(pos.items()):
  aa=alloc[ij]
  if not aa:
   groups.append(f'({num(c)}) * {mon(*ij)}');continue
  for z,(i,j,v) in enumerate(aa):
   lines.append(f'  have hb{idx}_{z} : {mon(i,j)} ≤ {num(S.Rational(1,M**(i+j)))} := by')
   lines.append(f'    have h := monomial_bound hs.le ht.le hS hT {i} {j}\n    norm_num [jointSmall] at h ⊢\n    exact h')
  group=f'({num(c)} - ('+' + '.join(f'({num(v)}) * {mon(i,j)}' for i,j,v in aa)+'))'
  lines.append(f'  have hg{idx} : 0 < {group} := by')
  lines.append('    linarith only ['+', '.join(f'hb{idx}_{z}' for z in range(len(aa)))+']')
  groups.append(f'{mon(*ij)} * {group}')
  gnames.append(f'hg{idx}')
 # avoid huge normalization of goal in positivity by splitting into sum
 lines.append(f'  calc\n    0 < '+ ' + '.join(groups) + ' := by positivity')
 lines.append(f'    _ = {goal} := by'+('\n      unfold '+' '.join(unfolds)+'\n      ring' if unfolds else ' ring'))
 lines.append('');audits.append(name)

for name,k,ct,f,P,e,sign,orient,pos,alloc in branches:
 L=label(name,k); sn='low' if sign==-1 else 'high'; name2=f'branch_sign_{L}_{sn}'
 goal=f'({sign*orient}) * branchF_{L} s t (branchP_{L} s t {"-" if sign==-1 else "+"} branchE_{L} s t)'
 proof(name2,goal,pos,alloc,[f'branchF_{L}',f'branchP_{L}',f'branchE_{L}'])

# Additional magnitude certificates for the Taylor centers.
for L,(name,k,ct,f,P,e,orient) in data.items():
 dev=S.expand(ct+P)
 bnd=2 if dev.subs({s:0,t:0})!=0 else (4*t if name in ('A','B','E+') else 4*(s+t))
 lines.append(f'def branchD_{L} (s t : ℝ) : ℝ := {expr(dev)}')
 lines.append(f'def branchM_{L} (s t : ℝ) : ℝ := {expr(bnd)}\n')
 for sg in [-1,1]:
  name2=f'branch_bound_{L}_{"lo" if sg==-1 else "hi"}'
  p=S.expand(bnd+sg*dev); pos,alloc=certpoly(p,name2)
  proof(name2,f'branchM_{L} s t {"-" if sg==-1 else "+"} branchD_{L} s t',pos,alloc,[f'branchM_{L}',f'branchD_{L}'])

# Root locations within 1/4 of the leading normalized center. These
# also certify separation of the distinct real roots of each small factor.
for L,(name,k,ct,f,P,e,orient) in data.items():
 y0=P.subs({s:0,t:0})
 for sg in [-1,1]:
  name2=f'branch_location_{L}_{"hi" if sg==-1 else "lo"}'
  pol=S.expand(S.Rational(1,4)+sg*(P-y0)-e); pos,alloc=certpoly(pol,name2)
  goal=f'(1/4:ℝ) {"-" if sg==-1 else "+"} (branchP_{L} s t - ({num(y0)})) - branchE_{L} s t'
  proof(name2,goal,pos,alloc,[f'branchP_{L}',f'branchE_{L}'])

names={'H':'H','I':'I','Z':'Z','U':'U','E-':'Minus','E+':'Plus'}
for name,L in names.items():
 lines += [f'def approxCost{L} (s t : ℝ) : ℝ := {expr(Pcost[name])}',f'def approxError{L} (s t : ℝ) : ℝ := {expr(errors[name])}','']
for name,p,pos,alloc in comparisons:
 if name.endswith('_H'):
  J=name[0];goal=f'approxCost{J} s t - approxCostH s t - approxError{J} s t - approxErrorH s t'; us=[f'approxCost{J}','approxCostH',f'approxError{J}','approxErrorH']
 elif name=='plus_minus':
  goal='approxCostPlus s t - approxCostMinus s t - approxErrorPlus s t - approxErrorMinus s t';us=['approxCostPlus','approxCostMinus','approxErrorPlus','approxErrorMinus']
 else:
  sign=-1 if name=='transition_neg1' else 1
  goal=f'2000*(s+t)^3 {"-" if sign==-1 else "+"} (approxCostH s t - approxCostMinus s t - (2*t-4*s+8*s*t-2*s^2)) - approxErrorH s t - approxErrorMinus s t';us=['approxCostH','approxCostMinus','approxErrorH','approxErrorMinus']
 proof('cost_certificate_'+name,goal,pos,alloc,us)
# Each normalized root is also a root of the original candidate polynomial.
# Use ordinary real polynomial expressions (not a transcendental approximation).
for name,(p,rr) in rows.items():
 L=label(name,0)[:-1]
 p0=S.Poly(S.expand(p),r,n,x)
 body=' + '.join(f'({num(v)}) * (r^{i} * n^{j} * x^{k})' for (i,j,k),v in p0.terms())
 lines += [f'def candidatePoly_{L} (r n x : ℝ) : ℝ := {body}','']
 for k,_ in enumerate(rr):
  ll=label(name,k);center,target,sp,tp=normalizations[(name,k)]
  # print center in terms of (r,n) using a compact polynomial.
  cc=S.Poly(S.expand(center),r,n)
  cbody=' + '.join(f'({num(v)}) * (r^{i} * n^{j})' for (i,j),v in cc.terms()) if not cc.is_zero else '0'
  lines += [f'def branchCenter_{ll} (r n : ℝ) : ℝ := {cbody}',f'theorem branch_normalization_{ll} {{s t y : ℝ}} (hs : s ≠ 0) (ht : t ≠ 0) :',f'    branchF_{ll} s t y = s^{sp}*t^{tp}*candidatePoly_{L} s⁻¹ t⁻¹ (branchCenter_{ll} s⁻¹ t⁻¹+y) := by',f'  unfold branchF_{ll} candidatePoly_{L} branchCenter_{ll}', '  field_simp [hs,ht] <;> ring','']
  audits.append(f'branch_normalization_{ll}')
lines.extend(['end','end UnifiedSpectralRigidityLean.V05',''])
root=Path(__file__).resolve().parent
out=root/'UnifiedSpectralRigidityLean/V05/JointPolynomialCertificates.lean'
out.write_text('\n'.join(lines))
(root/'checkpoint6_certificate_names.txt').write_text('\n'.join(audits)+'\n')
print('Emitted',len(audits),'Lean sign certificates,',len(lines),'source lines')
