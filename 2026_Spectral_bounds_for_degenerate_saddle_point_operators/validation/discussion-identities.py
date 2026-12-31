"""Independent calculations for applications review. SymPy 1.14; exact symbolic arithmetic."""
from sympy import Matrix, diag, zeros, sqrt, Rational as R, symbols, factor, simplify, eye, det
s, t, z, e, d = symbols('s t z e d',real=True)
def saddle(A,B):
 return A.row_join(B.T).col_join(B.row_join(zeros(B.rows)))
one=saddle(diag(0,1,4),Matrix([[1,-1,0],[1/sqrt(3),1/sqrt(3),-2/sqrt(3)]])/sqrt(2))
Q=saddle(diag(0,1,2),Matrix([[3,0,0],[0,0,3]]))
p=s**3-t*s**2-s+(1+t)/3
F=sum(1/(1-s*s+s*lam) for lam in [0,1,4])/3
assert simplify((F-1)*(1-s*s)*(1-s*s+s)*(1-s*s+4*s)/s-one.charpoly(s).as_expr().subs(one.charpoly(s).gen,s))==0
assert simplify(F.subs(s,R(3,5)))==R(8475,9424)
assert p.subs({s:R(5661,10000),t:4})>0>p.subs({s:R(5662,10000),t:4})
assert F.subs(s,R(6824,10000))<1<F.subs(s,R(6825,10000))
coupled=saddle(diag(R(1,4),1),Matrix([[sqrt(z),sqrt(1-z)]]))
q=simplify(det(s*eye(3)-coupled))
assert simplify(q-(s**3-R(5,4)*s**2-R(3,4)*s+R(1,4)+R(3,4)*z))==0
assert q.subs({z:R(1,2),s:R(55061614,10**8)})>0>q.subs({z:R(1,2),s:R(55061615,10**8)})
assert (R(1,2)-R(1,4))/(R(5,12)*(1-R(1,4)))==R(4,5)
assert simplify(q.subs(z,R(5,12))-(s+R(3,4))*(s-R(1,2))*(s-R(3,2)))==0
assert factor(det(s*eye(5)-Q))==(s-3)*(s-1)*(s+3)*(s**2-2*s-9)
print("saddle §4.3:",factor(det(s*eye(5)-one)))
print("normalized Appendix A cubic:",q," factor at 5/12:",factor(q.subs(z,R(5,12))))
print("Auxiliary zero/negative inputs witness polynomial:",factor(det(s*eye(5)-Q)))
print("Auxiliary vanishing inf-sup witness polynomial:",factor(det(s*eye(3)-saddle(diag(1,2),Matrix([[0,d]])))))
print("Exact rational inclusions verified.")
