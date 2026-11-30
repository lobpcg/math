"""Diagnostic extension beyond dyadic diagonal/Hadamard examples.

Three independent starts; a generic dense clustered matrix and an irreducible
sparse tridiagonal matrix; sequential software versus native reductions.
No band certificate is inferred from computed eigenvalues in this file.
"""
from pathlib import Path
import json
import numpy as np
from scipy.sparse import csr_matrix
from lanczos_experiments import lanczos_inexact,lanczos_exact,reduced_perturbation_norms
OUT=Path(__file__).resolve().parent/'validation'

def main():
    rng=np.random.default_rng(20261117);n=8
    q,_=np.linalg.qr(rng.normal(size=(n,n)))
    dense=(q*np.array([1,1.0001,1.0002,2,3,4,7,12]))@q.T;dense=(dense+dense.T)/2
    tri=np.diag(np.arange(1,n+1)/4)+np.diag(np.full(n-1,.125),1)+np.diag(np.full(n-1,.125),-1)
    rows=[]
    for family,A in [('dense_clustered',dense),('sparse_tridiagonal',tri)]:
        for seed in (101,202,303):
            q0=np.random.default_rng(seed).normal(size=n)
            for backend in ('software','numpy'):
                run=lanczos_inexact(A,q0,2*n,24,backend=backend)
                a,raw,al,be=run.arrays()
                # A sparse-index callback operating in the supplied private mp context.
                sp=csr_matrix(a)
                def callback(ctx,v):
                    return ctx.matrix([sum((ctx.mpf(float(sp.data[j]))*v[int(sp.indices[j])] for j in range(sp.indptr[i],sp.indptr[i+1])),ctx.mpf(0)) for i in range(n)])
                # The public API accepts an operator callback through matvec=.
                ref=lanczos_exact(a,raw[:,0],dps=80)
                norms=reduced_perturbation_norms(a,raw,al,be,dps=70)
                assert float(ref.orthogonality)<1e-76
                rows.append(dict(family=family,seed=seed,backend=backend,k=len(al),
                    reference_steps=len(ref.alpha),reference_orthogonality=str(ref.orthogonality),
                    diagnostic_norm_E_F=norms['diagnostic_norm_E_frobenius']))
            # Verify the sparse callback against the dense high-precision reference.
            sparse_ref=lanczos_exact(None,raw[:,0],dps=80,matvec=callback,dimension=n)
            delta=max(abs(x-y) for x,y in zip(sparse_ref.alpha,ref.alpha))
            assert delta<mp_threshold(70)
    out=dict(cases=rows,status='passed',spectral_inputs='Computed eigenvalues are not used for certification.',
             horizon='Only the prescribed finite prefixes were checked; compatible infinite-history models are not asserted.')
    (OUT/'additional_cases.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8',newline='\n')
    print(json.dumps({'status':'passed','additional_inexact_runs':len(rows),'sparse_callback_comparisons':6},indent=2))

def mp_threshold(exponent):
    import mpmath as mp
    ctx=mp.mp.clone();ctx.dps=80
    return ctx.mpf(10)**(-exponent)
if __name__=='__main__':main()
