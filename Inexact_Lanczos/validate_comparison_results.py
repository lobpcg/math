"""Validate all saved default-suite cases without rerunning the Lanczos kernels.

Floating diagnostics use explicit tolerances; interval claims use exact rational
endpoint comparisons. Eigenvalue pairing from binary64 eigensolvers at p=53 is
not a certificate, and is deliberately not asserted as an exact inequality.
"""
from pathlib import Path
from fractions import Fraction
import json
import numpy as np
from lanczos_experiments import ritz_diagnostics
D=Path(__file__).resolve().parent/'comparison_data'

def main():
    d=json.loads((D/'comparison_results.json').read_text());rows=d['rows'];assert len(rows)==54
    for r in rows:
        assert r['reference_steps']==r['n']
        assert float(r['reference_orthogonality'])<1e-98
        assert float(r['reference_ritz_relative'])<1e-98
        assert float(r['reference_recurrence_relative'])<1e-98
        for field in ['lift_orthogonality','lift_recurrence_relative','observation_error','compression_error_relative']:assert r[field]<1e-14
        assert r['radius_F_relative']<=r['radius_local_relative']
        assert r['scale_equivariance_raw_max']==r['scale_equivariance_coeff_max']==0
    for c in d['intervals']:
        lo=Fraction(c['lower_fraction']);hi=Fraction(c['upper_fraction']);upper=Fraction(c['certified_radius_fraction'])
        assert 0<lo<=hi<upper
        r=Fraction(c['continuous_radius_fraction']);assert r==5*upper/4
        assert 2*r<Fraction(1,4*c['n'])
        assert 'exact_obstruction' in c and c['exact_obstruction']['log10_lower']>=0
    assert len(d['intervals'])==8
    for x in d['extra']['lifted_reference']:
        for key in ['alpha_error_relative','beta_error_relative','lifted_vector_error','projection_error']:assert float(x[key])<1e-90
    max_angle_excess=0.;max_pair_excess=0.
    for p in D.glob('*_e0.npz'):
        x=np.load(p);z=ritz_diagnostics(x['A'],x['raw'],x['alpha'],x['beta'],x['eigenvalues'],x['eigenvectors'])
        max_angle_excess=max(max_angle_excess,z['angle_bound_violation'])
        assert z['angle_bound_violation']<1e-13
        max_pair_excess=max(max_pair_excess,z['pair_bound_excess']);assert z['pair_bound_excess']<1e-13
    out={'main_cases_checked':54,'interval_certificates_checked':8,'independent_lifted_runs_checked':2,
         'maximum_angle_bound_excess_binary64':max_angle_excess,
         'maximum_overlap_bound_excess_binary64':max_pair_excess,
         'status':'passed explicit numerical tolerances and rational endpoint comparisons'}
    (D/'validation.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8',newline='\n');print(json.dumps(out,indent=2))
if __name__=='__main__':main()
