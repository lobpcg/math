"""Construct and certify a scalar continuous model for a recorded two-step run.

LP results choose rational data only. ALL moment, interpolation, norm, centroid,
and polynomial-bound assertions below are checked with Fraction arithmetic.
The reported Gram eigenvalues and plots are explicitly numerical diagnostics.
Produces the actual piecewise density and algebraic J,W,L,D functions in JSON.
"""
from pathlib import Path
from fractions import Fraction as F
import json
import argparse
from math import isqrt
import numpy as np
from scipy.optimize import linprog
import mpmath as mp
from lanczos_experiments import problem, lanczos_inexact, interval_radius, _exact_rat
OUT=Path(__file__).resolve().parent/'continuous_example'

def dot(a,b): return sum((x*y for x,y in zip(a,b)),F(0))
def solve(a,b):
    q=[list(row)+[v] for row,v in zip(a,b)];n=len(q)
    for i in range(n):
        j=next(j for j in range(i,n) if q[j][i]);q[i],q[j]=q[j],q[i]
        v=q[i][i];q[i]=[x/v for x in q[i]]
        for j in range(n):
            if j!=i:
                v=q[j][i];q[j]=[x-v*y for x,y in zip(q[j],q[i])]
    return [q[i][-1] for i in range(n)]
def mul(p,q):
    z=[F(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):z[i+j]+=x*y
    return z

def integrate(p,a,b): return sum((c*(b**(j+1)-a**(j+1))/(j+1) for j,c in enumerate(p)),F(0))
def value(p,x):return sum((a*x**j for j,a in enumerate(p)),F(0))
def normed_legendre4(a,b):
    x=[-(a+b)/(b-a),2/(b-a)];x2=mul(x,x);x4=mul(x2,x2)
    p=[F(3,8)]+[F(0)]*4
    for j,c in enumerate(x2):p[j]-=F(30,8)*c
    for j,c in enumerate(x4):p[j]+=F(35,8)*c
    scale2=9/(b-a)
    for j in range(4):assert integrate([F(0)]*j+p,a,b)==0
    assert scale2*integrate(mul(p,p),a,b)==1
    assert scale2*integrate([F(0)]+mul(p,p),a,b)==(a+b)/2
    return dict(interval=[a,b],polynomial=p,normalizing_factor_squared=scale2)

def scalar_json(x):
    if isinstance(x,F):return str(x)
    if isinstance(x,dict):return {k:scalar_json(v) for k,v in x.items()}
    if isinstance(x,(list,tuple)):return [scalar_json(v) for v in x]
    return x

def polynomial_lower(row,al,be,lam,r):
    """Degree-two grid LP, followed by exact supremum rescaling.

    Returns a feasible polynomial, NOT a certified globally optimal solution.
    Exact quadratic extrema remove any dependence on grid density for validity.
    """
    def ztimes(x):
        return [((al[j] if j<2 else 0)-lam)*x[j]/r+
                (be[j-1]*x[j-1]/r if j else 0)+
                (be[j]*x[j+1]/r if j<2 else 0) for j in range(3)]
    e=[F(1),F(0),F(0)];z=ztimes(e);z2=ztimes(z)
    ell=[dot(row,x) for x in (e,z,z2)]
    cheb=max(abs(ell[0]),abs(ell[1]),abs(2*ell[2]-ell[0]))
    grid=np.linspace(-1,1,1001);basis=np.array([np.ones_like(grid),grid,grid**2]).T
    objective=np.array(list(map(float,ell)));objective/=max(abs(objective))
    lp=linprog(-objective,A_ub=np.vstack([basis,-basis]),b_ub=np.ones(2*len(grid)),bounds=[(None,None)]*3,method='highs')
    assert lp.success
    p=[F(str(round(float(x),14))) for x in lp.x]
    candidates=[F(-1),F(1)]
    if p[2] and -1<=-p[1]/(2*p[2])<=1:candidates.append(-p[1]/(2*p[2]))
    bound=max(abs(value(p,t)) for t in candidates)
    p=[c/bound for c in p];assert max(abs(value(p,t)) for t in candidates)==1
    lower=abs(dot(p,ell))
    # Retain the best verified candidate, including the GA Chebyshev family.
    if lower<cheb:
        pcs=[[F(1),F(0),F(0)],[F(0),F(1),F(0)],[F(-1),F(0),F(2)]]
        p=max(pcs,key=lambda p:abs(dot(p,ell)));lower=cheb
    return dict(coefficients_in_x=p,exact_lower=lower,chebyshev_lower=cheb,
                improvement_ratio=float(lower/cheb),certified_optimal=False)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--refit',action='store_true',help='Choose new density cells with the LP instead of replaying preserved cells')
    args=parser.parse_args();OUT.mkdir(exist_ok=True)
    previous=json.loads((OUT/'construction.json').read_text()) if (OUT/'construction.json').exists() and not args.refit else None
    A,q0,lam,_=problem(4,'diagonal');run=lanczos_inexact(A,q0,2,24)
    A,raw,alpha,beta=run.arrays();np.savez(OUT/'recorded_run.npz',A=A,raw=raw,alpha=alpha,beta=beta)
    al=list(map(_exact_rat,alpha));be=list(map(_exact_rat,beta));centers=list(map(_exact_rat,lam));r=F(1,50)
    cert=interval_radius(A,raw,alpha,beta,correction='optimal');assert F(cert['certified_radius_fraction'])<r
    Z=[[al[0],be[0],F(0)],[be[0],al[1],be[1]],[F(0),be[1],F(0)]]
    v=[F(1),F(0),F(0)];target=[]
    for _ in range(5):target.append(v[0]);v=[dot(row,v) for row in Z]
    cells=[(c-r+2*r*j/24,c-r+2*r*(j+1)/24) for c in centers for j in range(24)]
    moments=[[integrate([F(0)]*d+[F(1)],a,b)/(b-a) for a,b in cells] for d in range(6)]
    tau=F(1,10**6);baseline=[sum(row)/len(cells) for row in moments]
    rhs=[target[d]-tau*baseline[d] for d in range(5)]
    if previous is None:
        lp=linprog(np.zeros(len(cells)),A_eq=np.array(moments[:5],float),b_eq=np.array(rhs,float),bounds=(0,None),method='highs-ds')
        assert lp.success,lp.message
        support=np.flatnonzero(lp.x>1e-10).tolist()
    else:
        # Replaying the selected cells makes exact reproduction independent of
        # which basic feasible solution a future LP implementation selects.
        support=previous.get('selected_density_cells')
        if support is None:
            support=[j for j,item in enumerate(previous['density_cells']) if F(item['density'])>tau/(8*r)]
    assert len(support)==5 and len(set(support))==5 and all(0<=j<len(cells) for j in support)
    weights=solve([[moments[d][j] for j in support] for d in range(5)],rhs)
    assert min(weights)>0
    assert all(tau*baseline[d]+sum(w*moments[d][j] for w,j in zip(weights,support))==target[d] for d in range(5))
    density=[tau/(8*r)]*len(cells)
    for j,w in zip(support,weights):density[j]+=w/(cells[j][1]-cells[j][0])
    assert min(density)>0
    # Orthonormal polynomials fixed by the recorded Jacobi coefficients.
    p0=[F(1)];p1=[-al[0]/be[0],1/be[0]]
    p2=mul([-al[1],F(1)],p1);p2[0]-=be[0];p2=[v/be[1] for v in p2]
    polys=[p0,p1,p2]
    def weighted(p,band=None):
        indices=range(len(cells)) if band is None else range(24*band,24*(band+1))
        return sum((density[j]*integrate(p,*cells[j]) for j in indices),F(0))
    for i in range(3):
        for j in range(3):assert weighted(mul(polys[i],polys[j]))==int(i==j)
    coeffs=[];Hs=[];grams=[];rows=[]
    for i,lam_i in enumerate(centers):
        gram=[[weighted(mul(p,q),i) for q in polys] for p in polys]
        row=[_exact_rat(x) for x in raw[i]];h=solve(gram,row)
        coeffs.append(h);Hs.append(dot(row,h));grams.append(gram);rows.append(row)
    scale_budget=5*max([F(1)]+Hs)
    denominator=isqrt(scale_budget.numerator//scale_budget.denominator)
    while denominator**2<scale_budget:denominator+=1
    c=F(1,denominator)
    bands=[]
    for i,lam_i in enumerate(centers):
        poly=[sum(coeffs[i][j]*(polys[j][d] if d<len(polys[j]) else 0) for j in range(3)) for d in range(3)]
        sigma=c*c*Hs[i];d=c*c*weighted(mul([-lam_i,F(1)],mul(poly,poly)),i)
        assert abs(d)<=r*sigma and sigma<=F(1,5)
        funcs=[]
        for l,h in [(-F(3,4),-F(1,4)),(F(1,4),F(3,4)),(-F(1,4),-F(1,8)),(F(1,8),F(1,4))]:
            lo,hi=lam_i+l*r,lam_i+h*r
            candidates=[(max(a,lo),min(b,hi)) for a,b in cells[24*i:24*(i+1)] if max(a,lo)<min(b,hi)]
            a,b=max(candidates,key=lambda ab:ab[1]-ab[0]);funcs.append(normed_legendre4(a,b))
        mu=[sum(f['interval'])/2-lam_i for f in funcs]
        wm=((1-sigma)*mu[1]+d)/(mu[1]-mu[0]);wp=(-d-mu[0]*(1-sigma))/(mu[1]-mu[0])
        vm=mu[3]/(mu[3]-mu[2]);vp=-mu[2]/(mu[3]-mu[2])
        assert min(wm,wp,vm,vp)>=0 and sigma+wm+wp==1
        assert d+mu[0]*wm+mu[1]*wp==0 and vm+vp==1 and mu[2]*vm+mu[3]*vp==0
        for j in range(3):assert weighted(mul(poly,polys[j]),i)==rows[i][j]
        ctx=mp.mp.clone();ctx.dps=80;gm=ctx.matrix([[ctx.mpf(v.numerator)/v.denominator for v in row] for row in grams[i]])
        eig=ctx.eigsy(gm,eigvals_only=True)
        inv_columns=[solve(grams[i],[F(int(j==l)) for j in range(3)]) for l in range(3)]
        inv_inf=max(sum(abs(inv_columns[l][j]) for l in range(3)) for j in range(3))
        gram_inf=max(sum(abs(v) for v in row) for row in grams[i])
        bands.append(dict(center=lam_i,gram=grams[i],H=Hs[i],interpolation_polynomial=poly,
                          certified_min_gram_eigenvalue_lower=1/inv_inf,
                          certified_gram_condition_upper=gram_inf*inv_inf,
                          sigma=sigma,centered_interpolation_energy=d,correction_functions=funcs,
                          correction_weights=[wm,wp],W_weights=[vm,vp],
                          diagnostic_min_gram_eigenvalue=str(eig[0]),diagnostic_gram_condition=str(eig[2]/eig[0]),
                          obstruction=polynomial_lower(rows[i],al,be,lam_i,r)))
    tight_radius=F(cert['certified_radius_fraction'])*F(5,4)
    tight_candidates=[polynomial_lower(row,al,be,lam_i,tight_radius) for row,lam_i in zip(rows,centers)]
    tight_sq=sum(v['exact_lower']**2 for v in tight_candidates)
    tight_cheb_sq=sum(v['chebyshev_lower']**2 for v in tight_candidates)
    lower_sq=sum(b['obstruction']['exact_lower']**2 for b in bands)
    cheb_sq=sum(b['obstruction']['chebyshev_lower']**2 for b in bands)
    assert lower_sq<=1/(c*c) and lower_sq>=cheb_sq
    result=dict(setup=dict(n=4,k=2,precision_bits=24,radius=r,centers=centers,start=q0.tolist()),
                interval_radius_certificate=cert,polynomials=polys,moment_targets=target,
                selected_density_cells=support,
                density_cells=[dict(interval=ab,density=w) for ab,w in zip(cells,density)],
                c=c,observation_norm=1/c,bands=bands,
                tight_band_polynomial_pilot=dict(radius=tight_radius,candidates=tight_candidates,
                    exact_lower_squared=tight_sq,Chebyshev_lower_squared=tight_cheb_sq,
                    diagnostic_improvement=float(tight_sq/tight_cheb_sq)**0.5),
                multiband_polynomial_lower_squared=lower_sq,multiband_Chebyshev_lower_squared=cheb_sq,
                diagnostic_polynomial_lower=float(lower_sq)**0.5,
                diagnostic_multiband_improvement=float(lower_sq/cheb_sq)**0.5,
                formulas={'b':'sqrt(w)', 'phi_j':'p_{j-1} sqrt(w)',
                  'h_i':'c sqrt(w) interpolation_polynomial_i + sqrt(wm) e_minus + sqrt(wp) e_plus, supported on I_i',
                  'J':'J e_i = h_i', 'W':'W e_i = sqrt(vm) u_minus + sqrt(vp) u_plus',
                  'L':'c J + sqrt(1-c^2) W', 'D':'J*/c', 'P':'L D',
                  'each_correction_function':'sqrt(normalizing_factor_squared) times polynomial on interval; zero outside'},
                exact_checks='positive density; moments 0..4; polynomial orthonormality; interpolation; correction orthogonality through degree 3; unit norms; centroids; nonnegative weights; valid quadratic supremum bounds',
                limitations='LP selects candidates only. Fraction checks certify feasibility, not optimality. No global best scale or best polynomial is claimed.')
    (OUT/'construction.json').write_text(json.dumps(scalar_json(result),indent=2)+'\n',encoding='utf-8',newline='\n')
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    fig,axes=plt.subplots(1,4,figsize=(11,2.8))
    for i,ax in enumerate(axes):
        inds=range(24*i,24*(i+1));x=[float(cells[j][0]) for j in inds]+[float(cells[24*i+23][1])];y=[float(density[j]) for j in inds]
        ax.stairs(y,x);ax.set_yscale('log');ax.set_title(f'Band {i+1}');ax.set_xlabel('t');ax.grid(alpha=.2)
    axes[0].set_ylabel('Positive density w(t)');fig.tight_layout()
    for ext in ('pdf','svg'):fig.savefig(OUT/f'density.{ext}')
    print(json.dumps({'status':'all exact rational assertions passed','observation_norm':str(1/c),
                      'polynomial_lower':result['diagnostic_polynomial_lower'],
                      'multiband_improvement':result['diagnostic_multiband_improvement'],
                      'min_Gram_eigenvalues':[b['diagnostic_min_gram_eigenvalue'] for b in bands]},indent=2))
if __name__=='__main__':main()
