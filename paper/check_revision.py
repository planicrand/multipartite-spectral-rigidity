"""Exact symbolic/rational checks for the v0.2 additions, not a universal proof."""
from fractions import Fraction as F
import random
import sympy as sp
r,j=sp.symbols('r j', positive=True)
a=(r-2)/r
w1=(r-j)**2/r**2
w0=j**2/r**2
wbar=j*(r-j)/r**2
relax=(r-1)/r**2-2*wbar+(r*wbar)**2-(j*(w1-wbar)**2+(r-j)*(w0-wbar)**2)/a
assert sp.factor(relax.subs(j,r-2)-(2-3/r-9/r**2))==0
assert sp.factor((2-3/r-9/r**2)-(2-4/(r-2)+9/r**2)) == (r-6)**2/(r**2*(r-2)) or sp.simplify((2-3/r-9/r**2)-(2-4/(r-2)+9/r**2)-(r-6)**2/(r**2*(r-2)))==0
print('Exact real relaxation endpoint and comparison identity: passed.')
# Direct matrix evaluations using integer scaled matrices; no float.
rng=random.Random(1211)
count=0
for R in range(3,13):
    p=sp.eye(R)*R-sp.ones(R)
    s=F(R-2,R-1); gap=F(2,R**2*(R-1)**2)
    for _ in range(100):
        h=rng.randrange(5)
        alpha=[rng.randrange(-3,4) for _ in range(R-1)]
        alpha.append(-h-sum(alpha))
        C=sp.Matrix(R,h,lambda i,j:rng.randrange(2))
        H=sp.zeros(h)
        for i in range(h):
            for j in range(i): H[i,j]=H[j,i]=rng.randrange(2)
        k=[sum(C[:,j]) for j in range(h)]
        z=F(-(R-1)**2*h+sum(x*x for x in k),R*(R-1))
        V=sp.diag(*alpha)+C*C.T
        N=-p*V*p/R**2
        S=H-C.T*(-sp.eye(R)+sp.ones(R)/(R-1))*C
        norm=lambda M: sum(x*x for x in M)
        val=z*z+F(norm(N))+F(norm(S))
        assert val>=0 and (val*R**2*(R-1)**2).denominator==1
        assert (val*R**2*(R-1)**2).numerator % 2 == 0
        assert z+F(sp.trace(N))+F(sp.trace(S))==0
        assert norm(N)==sp.trace(V*V)-2*(sum(x*x for x in V*sp.ones(R,1)))/sp.Integer(R)+sum(V)**2/sp.Integer(R)**2
        # A positive nonoptimal value cannot lie between the candidate and the next lattice point.
        assert val==0 or val==2*s*s or val>=2*s*s+gap
        count+=1
print(f'{count} seeded rational template checks: trace, even lattice and norm identity passed.')
# Direct minimizer of real relaxation for all j and modest r.
count=0
for R in range(3,17):
    P=sp.eye(R)-sp.ones(R)/R
    for j0 in range(R+1):
        q=sp.Matrix([1]*j0+[0]*(R-j0)); v=P*q
        w=sp.Matrix([x*x for x in v]); wb=sum(w)/R; a0=sp.Rational(R-2,R)
        beta=-sp.ones(R,1)/R-(w-wb*sp.ones(R,1))/a0
        assert sum(beta)==-1
        M=P*(sp.diag(*beta)+q*q.T)*P
        formula=sp.Rational(R-1,R**2)-2*wb+sum(w)**2-sum((x-wb)**2 for x in w)/a0
        assert sum(x*x for x in M)==formula
        count+=1
print(f'{count} exact direct checks of real-relaxation minimizer: passed.')
print('These checks supplement, not replace, the analytical proof.')
