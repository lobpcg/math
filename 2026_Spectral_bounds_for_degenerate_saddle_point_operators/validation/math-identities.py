"""Independent symbolic checks for the scalar reductions in the proof review."""
from sympy import Matrix, Symbol, cancel, diag, expand, eye, factor, simplify, sqrt, symbols

s,t,m,b,c,k,M = symbols('s t m b c k M', positive=True)
d = b**2-s**2
p = s**3-t*s**2-b**2*s+b**2*c
assert expand(d*(d+s*t)-b**2*(d+s*t-s*c)-s*p)==0
assert factor(p.subs(c,t)) == factor((s-t)*(s-b)*(s+b))
assert expand(p.subs(s,t)-b**2*(c-t))==0
assert expand(p.subs(s,b)-b**2*(c-t))==0
one_angle=Matrix([[m,0,b*sqrt(1-k**2)],[0,0,b*k],[b*sqrt(1-k**2),b*k,0]])
assert simplify((s*eye(3)-one_angle).det()-p.subs({t:m,c:m*k**2}, simultaneous=True))==0
neg=2*b**2/(sqrt(M**2+4*b**2)+M)
assert simplify(neg*(M+neg)-b**2)==0
# The nested three-level model: direct determinant of the Schur pencil.
x,y=symbols('x y', positive=True)
w=Matrix([1-x,x-y,y])
v=w.applyfunc(sqrt)
T=diag(d,d+s*m,d+s*t)
schur=T-b**2*v*v.T
F=b**2*sum(w[i]/T[i,i] for i in range(3))
assert cancel(schur.det()-T.det()*(1-F))==0
# The zero-mass limits are interpreted on 0 < s < b only.
assert cancel(F.subs({x:1,y:0,b:1,m:2})-1/(1+2*s-s**2))==0
print("PASS: chord difference, cubic endpoints/factorization, one-angle characteristic polynomial, negative endpoint, rank-one determinant and a no-root case.")
