"""Optional checks only. The paper's proofs do not depend on this script."""
import numpy as np
import sympy as sp
import itertools
from fractions import Fraction

rng = np.random.default_rng(1211)
print(f'NumPy {np.__version__}; SymPy {sp.__version__}')
# Exact checks of the three-dimensional quotient characteristic polynomial,
# using the similar (not symmetric) weighted quotient.
x,n,r=sp.symbols('x n r')
q=sp.Matrix([[0,(r-1)*n,1],[n-1,(r-2)*n,0],[n-1,0,0]])
assert sp.expand(q.charpoly(x).as_expr()-(x**3-(r-2)*n*x**2-(n-1)*((r-1)*n+1)*x+(r-2)*n*(n-1)))==0
for R in range(3,51):
    s=Fraction(R-2,R-1); b=Fraction(R-1,R)
    assert 0<s<b<1
    assert Fraction(R-2,R)>s*s
    for k in range(1,R-1):
        u=Fraction(k*(R-1-k),R-1)
        assert u>=s and ((u==s)==(k in (1,R-2)))
        if k>=2:
            wmax=Fraction(max(k,R-k)**2,R**2)
            norm4=Fraction(k*k*(R-k)**2,R**2)
            assert norm4>=4*wmax
print('Symbolic cubic and rational scalar inequalities: passed.')

def matrices(R,alpha,C,H):
    h=len(H); B=np.ones((R,R))-np.eye(R); P=np.eye(R)-np.ones((R,R))/R
    k=C.sum(axis=0)
    z=-(R-1)*h/R+np.sum(k*k)/(R*(R-1))
    N=-P@(np.diag(alpha)+C@C.T)@P
    S=H-C.T@(-np.eye(R)+np.ones((R,R))/(R-1))@C
    return B,P,z,N,S

def limits(R,alpha,C,H):
    _,_,z,N,S=matrices(R,alpha,C,H)
    d=np.r_[z,np.linalg.eigvalsh(N),np.linalg.eigvalsh(S)]
    assert abs(d.sum())<1e-9
    return np.array([np.abs(d).sum(),d@d])

def distances(R,alpha,C,H,n):
    B=np.ones((R,R))-np.eye(R); d=np.sqrt(n+alpha)
    Q=np.block([[d[:,None]*B*d[None,:],d[:,None]*C],[C.T*d[None,:],H]])
    a=np.linalg.eigvalsh(Q); target=np.r_[np.full(R-1,-n),np.zeros(len(H)),(R-1)*n]
    e=a-target
    return np.array([np.abs(e).sum(),e@e])

# Finite numerical sanity checks, not an enumeration of every template.
maxerr=0.; checks=0
for R in range(3,13):
    s=(R-2)/(R-1)
    c=np.zeros((R,1)); c[0,0]=1; a=np.zeros(R,dtype=int); a[0]=-1
    L=limits(R,a,c,np.zeros((1,1)))
    assert np.allclose(L,[2*s,2*s*s],atol=1e-10)
    print(f'r={R:2d}  limits={L[0]:.9f}, {L[1]:.9f}  n=10000 distances={distances(R,a,c,np.zeros((1,1)),10000)}')
    for _ in range(300):
        h=int(rng.integers(0,5)); alpha=rng.integers(-3,4,size=R); alpha[-1]=-h-alpha[:-1].sum()
        C=rng.integers(0,2,size=(R,h)); H=np.triu(rng.integers(0,2,size=(h,h)),1); H=H+H.T
        L=limits(R,alpha,C,H)
        if np.any((L>1e-8)&(L<np.array([2*s,2*s*s])-1e-8)):
            raise AssertionError((R,alpha,C,H,L))
        # The Frobenius identity in the proof.
        P=np.eye(R)-np.ones((R,R))/R; A=np.diag(alpha)
        assert np.isclose(np.linalg.norm(P@A@P,'fro')**2,(1-2/R)*(alpha@alpha)+(alpha.sum()/R)**2)
        observed=distances(R,alpha,C,H,10_000_000)
        maxerr=max(maxerr,float(np.max(np.abs(observed-L)/(1+L))))
        checks+=1
assert maxerr<1e-4
print(f'{checks} seeded random template tests passed; max relative-scaled discrepancy at n=10^7: {maxerr:.3g}')
print('These finite numerical checks are not a proof of the theorem.')
