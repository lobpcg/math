"""Verified interval width and exact-rational projection obstruction.

Reads the preserved binary32 run. The dilation is recomputed using mpmath
interval arithmetic. Raw-column polynomial bounds use exact rationals.
The normalized-column bounds enclose the exact column normalizations.
Requires numpy, scipy, and mpmath. Run from any directory.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import islice
import json
import numpy as np
import mpmath as mp

OUT = Path(__file__).resolve().parent
INTERVAL_DPS = 50
WORK_DPS = 80


def rat(x):
    return F(*float(x).as_integer_ratio())


def interval_radius(data, dps=INTERVAL_DPS):
    """Private-context enclosure of the exact stored binary inputs."""
    from lanczos_experiments import interval_radius as certify
    result = certify(np.diag(data['eigenvalues']), data['stored_vectors'],
                     data['alpha'], data['beta'], dps=dps, correction='optimal')
    assert F(result['upper_fraction']) < F('0.0000366')
    return result


def chebyshev_vectors(alpha, beta, center, radius):
    """Exact T_d((Z_m-center*I)/radius)e_1 for degrees 0 through k."""
    m = len(alpha)  # Includes the specified zero terminal diagonal.
    shifted = [(entry - center) / radius for entry in alpha]
    off = [entry / radius for entry in beta]
    previous = [F(0)] * m
    current = [F(1)] + [F(0)] * (m - 1)
    yield current
    for degree in range(1, m):
        product = [shifted[j] * current[j]
                   + (off[j-1] * current[j-1] if j else 0)
                   + (off[j] * current[j+1] if j+1 < m else 0)
                   for j in range(m)]
        following = product if degree == 1 else [2*x-y for x, y in zip(product, previous)]
        previous, current = current, following
        yield current


def normalized_target_certificates(data):
    """Enclose two bounds for the same mathematically normalized columns Q."""
    from lanczos_experiments import _interval_endpoint, _reduced_grams

    iv = mp.ctx_iv.MPIntervalContext()
    iv.dps = 100
    def enclose(r):
        return iv.mpf(r.numerator) / iv.mpf(r.denominator)

    centers = [rat(x) for x in data["eigenvalues"]]
    alpha = [rat(x) for x in data["alpha"]]
    beta = [rat(x) for x in data["beta"]]
    raw = iv.matrix([[enclose(rat(x)) for x in row] for row in data["stored_vectors"]])
    radius = F("0.0000416")
    if any(abs(a - b) <= 2 * radius for i, a in enumerate(centers) for b in centers[:i]):
        raise ValueError("The historical multiband comparison requires disjoint bands")

    lengths = [iv.sqrt(sum(raw[i,j]**2 for i in range(raw.rows))) for j in range(raw.cols)]
    lower_squared = F(0)
    for i, center in enumerate(centers):
        row = [raw[i,j] / length for j, length in enumerate(lengths)]
        best = F(0)
        for t in chebyshev_vectors(alpha + [F(0)], beta, center, radius):
            moment = sum(q * enclose(coefficient) for q, coefficient in zip(row, t))
            best = max(best, _interval_endpoint(abs(moment), 0))
        lower_squared += best**2

    # The reduced Gram identity uses the complete normalized columns, including
    # the terminal overlap. ||Delta_0||^2 <= (4/3)||E^T E||_infinity also holds
    # for the balanced extension because its new corner is a compression.
    gram, _ = _reduced_grams(iv, iv.diag([enclose(x) for x in centers]), raw,
                             [enclose(x) for x in alpha], [enclose(x) for x in beta])
    row_sum_upper = max(_interval_endpoint(sum(abs(gram[i,j]) for j in range(gram.cols)), 1)
                        for i in range(gram.rows))
    upper_squared = F(4,3) * row_sum_upper
    lower = "1.9627e151"
    upper = "3.0065e-5"
    if lower_squared <= F(lower)**2 or upper_squared >= F(upper)**2:
        raise ArithmeticError("Historical normalized-column certificate thresholds were not established")
    return {
        "dps": iv.dps,
        "columns": "stored dyadics divided by their exact Euclidean norms",
        "radius": "0.0000416",
        "radius_fraction": str(radius),
        "zero_leak_observation_norm_strict_lower": lower,
        "zero_leak_observation_norm_squared_lower_fraction": str(lower_squared),
        "balanced_zero_block_perturbation_norm_strict_upper": upper,
        "balanced_zero_block_perturbation_norm_squared_upper_fraction": str(upper_squared),
    }


def exact_obstruction(data):
    ctx = mp.mp.clone()
    ctx.dps = WORK_DPS
    raw = data["stored_vectors"]
    n, m = raw.shape
    k = m - 1
    scale = F(100)
    alpha_raw = [rat(x) for x in data["alpha"]] + [F(0)]
    beta_raw = [rat(x) for x in data["beta"]]
    alpha = [x / scale for x in alpha_raw]
    beta = [x / scale for x in beta_raw]
    r_cert = F("0.0000416")
    r_zero_block = F(5, 100000)
    out = []
    selected = None
    best_per_deg = {deg: [F(0)] * n for deg in range(k + 1)}
    best_zb = [F(0)] * n
    tau_last = {}
    for i in range(n):
        lam_i = rat(data["eigenvalues"][i])
        eigenvalue = lam_i / scale
        row = [rat(x) for x in raw[i]]
        f_row = [lam_i * row[j] - (alpha_raw[j] * row[j]
                                   + (beta_raw[j - 1] * row[j - 1] if j else 0)
                                   + beta_raw[j] * row[j + 1])
                 for j in range(k)]
        # Monomial moments ((Z_m - lam_i I)/a)^d e_1 and exact local-error identity
        vector = [F(1)] + [F(0)] * (m - 1)
        mon_by_deg = {}
        for degree in range(1, k + 1):
            prev_vector = vector
            assert prev_vector[m - 1] == 0
            vector = [(alpha[j] - eigenvalue) * vector[j]
                      + (beta[j - 1] * vector[j - 1] if j else 0)
                      + (beta[j] * vector[j + 1] if j + 1 < m else 0)
                      for j in range(m)]
            ell_signed = sum(row[j] * vector[j] for j in range(m))
            assert ell_signed == -sum(f_row[j] * prev_vector[j] for j in range(k)) / scale
            ell = abs(ell_signed)
            mon_by_deg[degree] = ell
            if i == n - 1 and degree == 24:
                selected = ell
                selected_z_sq = sum(v * v for v in vector)
        # Chebyshev moments T_d((Z_m - lam_i I)/r_cert) e_1 at r = 4.16e-5
        cheb_by_deg = {}
        best = F(0)
        for degree, coeffs in enumerate(chebyshev_vectors(alpha_raw, beta_raw, lam_i, r_cert)):
            value = abs(sum(x*y for x, y in zip(row, coeffs)))
            cheb_by_deg[degree] = value
            best = max(best, value)
            best_per_deg[degree][i] = best
        # Earlier comparison at the wider radius.
        best_zb[i] = max(abs(sum(x*y for x, y in zip(row, coeffs)))
                         for coeffs in chebyshev_vectors(alpha_raw, beta_raw, lam_i, r_zero_block))
        if i == n - 1:
            tau_last = cheb_by_deg
        if i in [0, n - 1]:
            ratio_mp = ctx.mpf((scale / r_cert).numerator) / (scale / r_cert).denominator
            for degree in [1, 2, 4, 8, 16, 24]:
                ell = mon_by_deg[degree]
                tau = cheb_by_deg[degree]
                x = ctx.mpf(ell.numerator) / ell.denominator
                t_mp = ctx.mpf(tau.numerator) / tau.denominator
                out.append({
                    "eigenvalue": float(data["eigenvalues"][i]),
                    "degree": degree,
                    "normalized_moment": ctx.nstr(x, 25),
                    "monomial_projection_norm_at_radius_4_16e_minus_5": ctx.nstr(x * (ratio_mp ** degree), 25),
                    "chebyshev_single_band_at_radius_4_16e_minus_5": ctx.nstr(t_mp, 25),
                })
    multiband_samples = {}
    for degree in [1, 2, 4, 8, 16, 24]:
        sq = sum(v * v for v in best_per_deg[degree])
        multiband_samples[str(degree)] = ctx.nstr(ctx.sqrt(ctx.mpf(sq.numerator) / sq.denominator), 25)
    # Single-band Chebyshev test at r0 = 66.63 for c = 1/5 (kappa = 5), using no cross-band disjointness.
    r0 = F("66.63")
    lam_last = rat(data["eigenvalues"][-1])
    row_last = [rat(x) for x in raw[-1]]
    coefficients = chebyshev_vectors(alpha_raw, beta_raw, lam_last, r0)
    terminal = next(islice(coefficients, k, None))
    tau_r0 = abs(sum(x * y for x, y in zip(row_last, terminal)))
    assert F("1.0530e-9") < selected < F("1.0531e-9")
    assert F("0.20108") ** 2 < selected_z_sq < F("0.20109") ** 2
    leakage_numerator = selected - 8 * ((r_cert / scale) ** 24)
    assert leakage_numerator > 0
    assert leakage_numerator**2 > (F("5.2368e-9") ** 2) * selected_z_sq
    assert (F("39.51") / 100) ** 24 < selected / 5
    assert (F("36.95") / 100) ** 24 < selected / 25
    assert tau_r0 > F(5)
    monomial_lower = selected * ((scale / r_cert) ** 24)
    assert monomial_lower > F(14595) * (10 ** 140)
    assert tau_last[24] > F(12243) * (10 ** 147)
    multiband_sq_24 = sum(v * v for v in best_per_deg[24])
    assert multiband_sq_24 > (F(15610) * (10 ** 147)) ** 2
    zb_sq_24 = sum(v * v for v in best_zb)
    assert zb_sq_24 > (F(18895) * (10 ** 145)) ** 2
    return {
        "moment_lower": "1.0530e-9",
        "moment_upper": "1.0531e-9",
        "moment_exact_numerator": str(selected.numerator),
        "moment_exact_denominator": str(selected.denominator),
        "local_recurrence_defect_identity_checked_all_bands_degrees": True,
        "monomial_vector_norm_lower": "0.20108",
        "monomial_vector_norm_upper": "0.20109",
        "incoming_leakage_strict_lower_at_kappa_8": "5.2368e-9",
        "monomial_minimum_radius_at_c_one_fifth_strict_lower": "39.51",
        "jordan_block_norm_strict_lower_at_kappa_5": "39.51",
        "jordan_block_norm_strict_lower_at_kappa_25": "36.95",
        "chebyshev_minimum_radius_at_c_one_fifth_strict_lower": "66.63",
        "monomial_projection_norm_at_radius_4_16e_minus_5_strict_lower": "1.4595e144",
        "chebyshev_single_band_at_radius_4_16e_minus_5_strict_lower": "1.2243e151",
        "chebyshev_multiband_at_radius_4_16e_minus_5_strict_lower": "1.5610e151",
        "zero_block_multiband_at_radius_5e_minus_5_strict_lower": "1.8895e149",
        "multiband_samples_at_radius_4_16e_minus_5": multiband_samples,
        "samples": out,
    }


def check_balanced_compression(data):
    # Binary64 validation of the separate stable finite construction.
    from scipy.linalg import block_diag, solve_triangular
    q=data["normalized_vectors"];lam=data["eigenvalues"].astype(float)
    n,m=q.shape;k=m-1;a=data["alpha"];b=data["beta"]
    R=np.triu(q.T@q,1);C=solve_triangular(np.eye(m)+R,np.eye(m));K=np.eye(m)-C
    U=[];Z=q@C
    for _ in range(m):U.append(Z);Z=Z@K
    Uplus=np.vstack(U);U=Uplus[:,:k];A=np.diag(lam);A0=np.diag(np.tile(lam,m))
    T=np.diag(a)+np.diag(b[:-1],1)+np.diag(b[:-1],-1)
    Tb=np.vstack([T,b[-1]*np.eye(k)[-1]])
    E=A0@U-Uplus@Tb
    Delta=-E@U.T-U@E.T+U@(U.T@E)@U.T
    Delta=(Delta+Delta.T)/2
    B=A0+Delta;J=np.vstack([np.eye(n)]*m)/np.sqrt(m)
    H=J.T@Delta@J
    balanced=block_diag(B,A-H)
    Jb=np.vstack([J,np.eye(n)])/np.sqrt(2)
    Ub=np.vstack([Uplus,np.zeros((n,m))])
    compression=np.linalg.norm(Jb.T@balanced@Jb-A,2)
    observation=np.linalg.norm(Jb.T@Ub-q/np.sqrt(2*m),2)
    assert compression<1e-11 and observation<1e-12
    return {"compression_error":float(compression),"observation_error":float(observation),
            "observation_scale":float(1/np.sqrt(2*m))}


def check_interpolation_construction():
    # Exact-rational verification of the new embedding identities on a small
    # uniform two-band example. Polynomials 1,t suffice to test the assembly;
    # the construction is independent of the choice of polynomial basis.
    centers=[F(-2),F(2)];radius=F(1,2)
    targets=[[F(1),F(1)],[F(1),F(-1)]]
    c=F(1,100)
    for lam,b in zip(centers,targets):
        # Probability weight 1/2 on each centered uniform band.
        moments=[F(1,2),lam/2,(lam*lam+radius*radius/3)/2,
                 (lam**3+lam*radius*radius)/2]
        g00,g01,g11=moments[:3];det=g00*g11-g01*g01
        coeff=[(g11*b[0]-g01*b[1])/det,(-g01*b[0]+g00*b[1])/det]
        s=c*c*sum(b[j]*coeff[j] for j in range(2))
        d=c*c*sum(coeff[i]*coeff[j]*(moments[i+j+1]-lam*moments[i+j])
                  for i in range(2) for j in range(2))
        assert s<=F(1,5)
        wp=(1-s)/2-d/radius;wm=(1-s)/2+d/radius
        assert wp>0 and wm>0
        assert s+wp+wm==1
        assert d+radius*(wp-wm)/2==0
        # Asymmetric subinterval expectations for scalar L^2(Lambda, dt) construction.
        mu_p = F(3, 8) * radius
        mu_m = -F(5, 8) * radius
        wp_asym = (-d - mu_m * (1 - s)) / (mu_p - mu_m)
        wm_asym = ((1 - s) * mu_p + d) / (mu_p - mu_m)
        assert wp_asym > 0 and wm_asym > 0
        assert s + wp_asym + wm_asym == 1
        assert d + mu_p * wp_asym + mu_m * wm_asym == 0
        for j in range(2):
            assert c*sum(coeff[i]*moments[i+j] for i in range(2))==c*b[j]
    return "exact rational interpolation, unit norm, and centered-energy identities passed"


def main():
    data=np.load(OUT/"lanczos_recorded_run.npz")
    result={"interval_precision_decimal_digits":INTERVAL_DPS,
            "norm_preserving_frobenius_certificate":interval_radius(data),
            "certified_discrete_radius":"0.0000366",
            "chosen_extra_radius":"0.000005",
            "certified_continuous_radius":"0.0000416",
            "certified_continuous_full_width":"0.0000832",
            "obstruction_test_radius":"0.0000416",
            "obstruction_applies_to_all_smaller_radii":True,
            "exact_polynomial_obstruction":exact_obstruction(data),
            "exact_obstruction_columns":"raw stored dyadics",
            "jordan_block_norm_threshold_scope":"unit lifted start with orthogonal band projections",
            "normalized_target_interval_certificates":normalized_target_certificates(data),
            "zero_block_balanced_compression_binary64_diagnostic":check_balanced_compression(data),
            "embedding_unit_test":check_interpolation_construction()}
    (OUT/"lanczos_geometry_certificates.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8",newline="\n")
    print(json.dumps({key:value for key,value in result.items() if key!="exact_polynomial_obstruction"},indent=2))
    print("Exact rational obstruction checks passed.")


if __name__=="__main__":main()
