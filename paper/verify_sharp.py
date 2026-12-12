"""Exact sharp rank-five and rank-six certificates; no floating point."""
if not __debug__: raise SystemExit("Run without -O: exact assertions are required.")
from verify import graph_matrices, char, count, bracket, D
from fractions import Fraction as F
import csv
from pathlib import Path

def bounds(p):
    neg=[v*(-1)**i for i,v in enumerate(p)]
    pos=[bracket(p,j,len(p)-1) for j in range(2,count(p,0)+1)]
    ne=[bracket(neg,j,len(p)-1) for j in range(3,count(neg,0)+1)]
    return (sum(max(0,l)**2 for l,h in pos+ne),sum(h*h for l,h in pos+ne),
            2*max(sum(max(0,l) for l,h in pos),sum(max(0,l) for l,h in ne)),
            2*max(sum(h for l,h in pos),sum(h for l,h in ne)))

def graph(n,edges):
    A=[[0]*n for _ in range(n)]
    for i,j in edges:A[i][j]=A[j][i]=1
    return A

p5=char(graph(5,[(0,1),(1,2),(2,3),(0,4),(1,4),(2,4),(3,4)]))
p6=char(graph(6,[(0,1),(0,4),(1,2),(1,3),(1,4),(1,5),(2,3),(3,4)]))
assert p5==[1,0,-7,-6,3,2] and p6==[1,0,-8,-6,6,2,-1]
assert bounds(p5)==(595368,597530,1236,1238)
assert bounds(p6)[1]<=792803
rows=[]
for n,expected,ns in [(5,34,9),(6,156,57),(7,1044,354)]:
    vals=[];total=extremal=0;others=[]
    for A in graph_matrices(n):
        total+=1;p=char(A)
        if p[-1]==0:continue
        v=bounds(p);vals.append(v)
        if (n==5 and p==p5) or (n==6 and p==p6):extremal+=1
        else:
            others.append(v)
            assert v[0]>(597530 if n==5 else 792803)
            assert v[2]>1238
        rows.append([n,' '.join(map(str,p)),*v])
    assert total==expected and len(vals)==ns
    if n in (5,6):assert extremal==1
    e=sorted(v[0] for v in vals);l=sorted(v[2] for v in vals)
    if n==5:assert e[:2]==[595368,763848] and l[:2]==[1236,1446]
    if n==6:assert e[:2]==[789812,824981] and l[0]==1892
    if n==7:assert e[0]==1400802
    print(n,total,len(vals),'E lower first two:',e[:2],'L lower first two:',l[:2],flush=True)
with Path(__file__).with_name('rank_certificates.csv').open('w',newline='') as f:
    w=csv.writer(f);w.writerow(['order','charpoly_desc','E_lower_x1e6','E_upper_x1e6','L_lower_x1000','L_upper_x1000']);w.writerows(rows)
print('SHARP GAP CERTIFICATE PASSED',flush=True)
