"""Exact integer/rational certificate for Conjecture 20 (arXiv:2610.18636v2).
Requires Python 3 and SymPy. No floating-point arithmetic, graph database,
or numerical eigensolver is used. Run with: python verify.py
"""
from itertools import combinations, product
from math import comb
from fractions import Fraction as F
import sympy as s
import csv, json, platform
from pathlib import Path
OUT = Path(__file__).resolve().parent

D=1000
T2=F(7,12); T1=F(11,9)

def changes(seq):
    seq=[v for v in seq if v]
    return sum(a*b<0 for a,b in zip(seq,seq[1:]))

def count(p,k,d=D):
    # descending coefficients; count roots strictly greater than k/d
    m=len(p)-1
    return changes([sum(p[m-j]*comb(j,i)*k**(j-i)*d**(m-j)
                        for j in range(i,m+1)) for i in range(m+1)])

def bracket(p,j,M):
    # j-th largest root, 1-indexed. All roots in [-M,M].
    lo,hi=-M*D-1,M*D+1
    while hi-lo>1:
        k=(lo+hi)//2
        if count(p,k)>=j: lo=k
        else: hi=k
    return lo,hi

def char(A):
    return list(map(int,s.Matrix(A).charpoly().all_coeffs()))

def graph_matrices(n):
    # Exhaustive isomorphism representatives by orbit marking.
    from itertools import permutations
    reps=[0]
    for k in range(1,n+1):
        edges=list(combinations(range(k),2)); idx={e:i for i,e in enumerate(edges)}
        old=list(combinations(range(k-1),2)); seen=set(); new=[]
        perm_maps=[[idx[tuple(sorted((p[i],p[j])))] for i,j in edges]
                   for p in permutations(range(k))]
        for oldmask in reps:
            base=sum(1<<idx[e] for i,e in enumerate(old) if oldmask>>i&1)
            for neighbors in range(1<<(k-1)):
                mask=base+sum(1<<idx[(i,k-1)] for i in range(k-1) if neighbors>>i&1)
                if mask in seen: continue
                new.append(mask)
                on=[i for i in range(len(edges)) if mask>>i&1]
                seen.update(sum(1<<pm[i] for i in on) for pm in perm_maps)
        reps=new
    for mask in reps:
        A=[[0]*n for _ in range(n)]
        for i,(u,v) in enumerate(edges):
            if mask>>i&1:A[u][v]=A[v][u]=1
        yield A

def tail_checks():
    for n,expected in [(5,34),(6,156)]:
        total=0; nonsingular=0; min2=F(999);min1=F(999)
        for A in graph_matrices(n):
            total+=1;p=char(A)
            if not p[-1]:continue
            nonsingular+=1; neg=[v*(-1)**i for i,v in enumerate(p)]
            a,b=count(p,0),count(neg,0);assert a+b==n
            pos=[max(0,bracket(p,j,n)[0]) for j in range(2,a+1)]
            ne=[max(0,bracket(neg,j,n)[0]) for j in range(3,b+1)]
            E=F(sum(v*v for v in pos+ne),D*D)
            L=F(2*max(sum(pos),sum(ne)),D)
            assert E>T2 and L>T1
            min2=min(min2,E);min1=min(min1,L)
        assert total==expected
        print('rank certificate:',n,total,nonsingular,'min E:',min2,'min 2max:',min1,flush=True)

def weighted_poly(A,w):
    return char([[A[i][j]*w[j] for j in range(len(w))] for i in range(len(w))])
PAW=[[0,1,1,1],[1,0,1,0],[1,1,0,0],[1,0,0,0]]
BULL=[[0,1,1,1,0],[1,0,1,0,1],[1,1,0,0,0],[1,0,0,0,0],[0,1,0,0,0]]
TRI=[[0,1,1],[1,0,1],[1,1,0]]

def structure_checks():
    # Fixed paw ordering: hub, triangle vertices, leaf.
    B=s.Matrix(PAW);inv=B.inv();core=[B[:,i] for i in range(4)]
    vs=[s.Matrix(v) for v in product((0,1),repeat=4) if any(v)]
    allowed=[v for v in vs if v not in core and (v.T*inv*v)[0]==0]
    assert {tuple(v) for v in allowed}=={(0,0,1,0),(0,1,0,0),(0,0,1,1),(0,1,0,1)} or False
    # these labels depend on the chosen paw ordering; printed for audit.
    print('additional patterns:',[tuple(v) for v in allowed],flush=True)
    for v in allowed:
        if v[3]:
            W=s.Matrix.hstack(*(core+[v])); A=W.T*inv*W
            assert count(char(A.tolist()),2,3)>=2
    small=[v for v in allowed if not v[3]]
    W=s.Matrix.hstack(*(core+small));A=W.T*inv*W
    assert all(x in (0,1) for x in A)
    assert count(char(A.tolist()),2,3)>=2
    for A,w in [(PAW,[3,3,3,2]),(BULL,[3,3,3,1,1])]:
        p=weighted_poly(A,w);assert count(p,2,3)>=2
        print('weighted exclusion:',w,p,flush=True)

def paw(a,b,c,d):return [1,0,-(a*b+a*c+b*c+a*d),-2*a*b*c,a*b*c*d]

def bull(a,b,c,d,e):
    # quotient rank four; fifth eigenvalue zero
    # use exact formula from trace/triangle and principal four minors
    return [1,0,-(a*b+a*c+b*c+a*d+b*e),-2*a*b*c,a*b*(c*d+c*e+d*e)]

def tri(a,b,c):return [1,0,-(a*b+a*c+b*c),-2*a*b*c]

def dist_bounds(p,n):
    m=len(p)-1; tar=[2*n]+[0]*(m-3)+[-n,-n]; lo1=lo2=hi1=hi2=0
    for j,q in enumerate(tar,1):
        lo,hi=bracket(p,j,3*n);lo-=q*D;hi-=q*D
        u=max(abs(lo),abs(hi));l=0 if lo<=0<=hi else min(abs(lo),abs(hi))
        lo1+=l;lo2+=l*l;hi1+=u;hi2+=u*u
    return (F(lo1,D),F(lo2,D*D)),(F(hi1,D),F(hi2,D*D))

def comps(N,k):
    for cuts in combinations(range(1,N),k-1):
        a=(0,)+cuts+(N,);yield tuple(a[i+1]-a[i] for i in range(k))

def finite_checks():
    # verify bull formula independently by symbolic determinant
    a,b,c,d,e=s.symbols('a b c d e');w=[a,b,c,d,e]
    p=s.Matrix([[BULL[i][j]*w[j] for j in range(5)] for i in range(5)]).charpoly().all_coeffs()
    assert all(s.expand(x-y)==0 for x,y in zip(p,bull(*w)+[0]))
    margins=[]
    global_best=[None,None]
    for n in range(3,30):
        _,upper=dist_bounds(paw(n-1,n,n,1),n)
        if n in (3,4): assert upper[0]<T1 and upper[1]<T2
        ct=0
        best=[None,None]
        def compare(kind, sizes, lower):
            for i in range(2):
                gap=lower[i]-upper[i]
                assert gap>0,(kind,n,sizes,lower,upper)
                record=(gap,n,kind,sizes)
                if best[i] is None or record < best[i]:best[i]=record
                if global_best[i] is None or record < global_best[i]:global_best[i]=record
        # n>=7: d=1, bull excluded. For all others check all sizes.
        for a,b,c,d in comps(3*n,4):
            if b>c or (n>=7 and d!=1) or (a,b,c,d)==(n-1,n,n,1):continue
            lower,_=dist_bounds(paw(a,b,c,d),n)
            compare('paw',(a,b,c,d),lower)
            ct+=1
        if n<7:
            for a,b,c,d,e in comps(3*n,5):
                if (a,d)>(b,e):continue
                lower,_=dist_bounds(bull(a,b,c,d,e),n)
                compare('bull',(a,b,c,d,e),lower)
                ct+=1
        if n<5:
            for a,b,c in comps(3*n,3):
                if not a<=b<=c or (a,b,c)==(n,n,n):continue
                lower,_=dist_bounds(tri(a,b,c),n)
                compare('tri',(a,b,c),lower)
                ct+=1
        margins.append([n,ct,*[str(v[0]) for v in best],*[v[2]+':'+','.join(map(str,v[3])) for v in best]])
        print('finite:',n,ct,'H upper',upper,'min margins',*[str(v[0]) for v in best],flush=True)
    assert sum(row[1] for row in margins)==20439
    with (OUT/'finite_margins.csv').open('w',newline='') as f:
        w=csv.writer(f);w.writerow(['n','count','min_L1_gap','min_squared_L2_gap','L1_candidate','L2_candidate']);w.writerows(margins)
    print('GLOBAL FINITE MARGINS:',global_best,flush=True)

# Polynomial sign certificate for all n>=30.
def infinite_checks():
    n,t=s.symbols('n t'); N=30
    def certified(q):
        cs=s.Poly(s.expand(q.subs(n,t+N)),t).all_coeffs()
        if all(v>=0 for v in cs) and cs[-1]>0:return 1,cs
        if all(v<=0 for v in cs) and cs[-1]<0:return -1,cs
        if all(v==0 for v in cs):return 0,cs
        return None,cs
    records=[]
    for da in range(-9,5):
        for db in range(-9,5):
            dc=-1-da-db
            if not db<=dc<=4 or dc< -9 or (da,db,dc)==(-1,0,0):continue
            p=list(map(s.sympify,paw(n+da,n+db,n+dc,1)))
            targets=[-n,-n,0,2*n]
            def witness(j,mag):
                for side in (-1,1):
                    q=targets[j]+side*s.Rational(mag.numerator,mag.denominator)
                    vals=[certified(s.expand(sum(p[4-k]*comb(k,i)*q**(k-i) for k in range(i,5)))) for i in range(5)]
                    signs=[v[0] for v in vals]
                    if None in signs:continue
                    c=changes(signs)
                    if (side==-1 and c<=3-j) or (side==1 and c>=4-j):
                        return dict(j=j+1,side=side,eta=str(mag),count=c,signs=''.join('+' if z==1 else '-' if z==-1 else '0' for z in signs),coefficients=[[str(z) for z in v[1]] for v in vals])
            first=next((v for j in range(4) if (v:=witness(j,F(2,3))) is not None),None)
            if first:
                records.append(dict(offsets=[da,db,dc],witnesses=[first]));continue
            ds=[]
            for j in range(4):
                v=next((v for mag in map(F,('3/5','1/2','2/5','3/10','1/5','1/10')) if (v:=witness(j,mag)) is not None),None)
                assert v is not None;ds.append(v)
            lower=[F(v['eta']) for v in ds]
            assert lower==list(map(F,('1/2','1/2','2/5','1/2')))
            assert sum(lower)>T1 and sum(z*z for z in lower)>T2
            records.append(dict(offsets=[da,db,dc],witnesses=ds))
    assert len(records)==55 and sum(len(r['witnesses'])==1 for r in records)==52
    (OUT/'uniform_certificates.json').write_text(json.dumps(records,indent=2)+'\n')
    with (OUT/'uniform_certificates.csv').open('w',newline='') as f:
        w=csv.writer(f);w.writerow(['alpha','beta','gamma','root','side','eta','count','signs'])
        for r in records:
            for v in r['witnesses']:w.writerow([*r['offsets'],*[v[k] for k in ('j','side','eta','count','signs')]])
    print('infinite:',len(records),'single witnesses: 52; joint witnesses: 3',flush=True)

if __name__=='__main__':
    if not __debug__: raise SystemExit("Run without -O: exact assertions are required.")
    print("Python",platform.python_version(),"SymPy",s.__version__,flush=True)
    tail_checks();structure_checks();finite_checks();infinite_checks()
    print('ALL CERTIFICATES PASSED',flush=True)
