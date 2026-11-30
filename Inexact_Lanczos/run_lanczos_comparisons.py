"""Run deterministic Lanczos experiments and preserve all inputs and results.

OPENBLAS_NUM_THREADS=1 python3 run_lanczos_comparisons.py
Default: 2 families x 3 sizes x 3 precisions x 3 norms. --quick reduces sweep.
--skip-interval omits rigorous certificates. Historical report files are intact.
"""
from pathlib import Path
import argparse,json,csv,time,platform,sys
from fractions import Fraction
import numpy as np
import scipy
import mpmath as mp
from scipy.linalg import eigh
from lanczos_experiments import (problem,lanczos_inexact,lanczos_exact,finite_model,
    dense_balanced_model,ritz_diagnostics,interval_radius,exact_polynomial_obstruction,
    exact_multiband_obstruction,lifted_reference)
OUT=Path(__file__).resolve().parent/'comparison_data'

def ref_diagnostics(ref,eigenvalues):
    ctx=mp.mp.clone();ctx.dps=100;k=len(ref.alpha);T=ctx.matrix(k,k)
    for j in range(k):
        T[j,j]=ref.alpha[j]
        if j:T[j,j-1]=T[j-1,j]=ref.beta[j-1]
    theta=ctx.eigsy(T,eigvals_only=True);scale=max(abs(x) for x in eigenvalues)
    err=max(abs(theta[j]-ctx.mpf(float(eigenvalues[j]))) for j in range(k))/scale
    return dict(reference_steps=k,reference_orthogonality=ref.orthogonality,
                reference_recurrence_relative=ctx.nstr(ctx.mpf(ref.recurrence_residual)/scale,25),reference_ritz_relative=ctx.nstr(err,25))

def spectral_check(model,eigenvalues,V):
    B,Jb=dense_balanced_model(model);w,Z=eigh(B,driver='evd');n=len(eigenvalues);m=model['k']+1
    a=max(abs(eigenvalues));delta=model['radius_frobenius'];gaps=np.diff(eigenvalues)
    dist=np.max(abs(w-np.repeat(eigenvalues,m+1)))/a
    out=dict(spectral_pairing_error_relative=float(dist),spectral_radius_ratio=float(dist*a/delta))
    if 2*delta>=min(gaps):out['band_test']='bands overlap';return out
    leak=[];bound=[];counts=[];ratios=[]
    for i,lam in enumerate(eigenvalues):
        select=abs(w-lam)<=delta+2e-14*a;counts.append(int(sum(select)))
        z=Jb@V[:,i];inband=Z[:,select]@(Z[:,select].T@z)
        l=np.linalg.norm(z-inband);gap=min(abs(np.delete(eigenvalues,i)-lam));b=delta/(gap-delta)
        leak.append(l);bound.append(b);ratios.append(l/b)
    out.update(band_test='disjoint',band_counts=counts,maximum_leakage=float(max(leak)),
               maximum_leakage_bound=float(max(bound)),maximum_leakage_ratio=float(max(ratios)))
    return out

def save_checkpoint(rows,extra,intervals):
    OUT.mkdir(exist_ok=True)
    (OUT/'comparison_results.json').write_text(json.dumps(dict(rows=rows,extra=extra,intervals=intervals),indent=2)+'\n',encoding='utf-8',newline='\n')
    keys=sorted(set().union(*(r.keys() for r in rows)))
    with (OUT/'comparison_results.csv').open('w',encoding='utf-8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=keys);w.writeheader();w.writerows(rows)

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--quick',action='store_true');parser.add_argument('--skip-interval',action='store_true')
    parser.add_argument('--from-npz',action='store_true',help='Recompute all diagnostics and certificates from preserved NPZ trajectories')
    parser.add_argument('--sizes',nargs='+',type=int,default=[8,16,32])
    parser.add_argument('--precisions',nargs='+',type=int,default=[11,24,53])
    parser.add_argument('--norm-exponents',nargs='+',type=int,default=[-20,0,20])
    args=parse_args_and_validate(parser);OUT.mkdir(exist_ok=True);rows=[];extra={};intervals=[];cache={};start=time.time()
    ns=[8] if args.quick else args.sizes;ps=[24] if args.quick else args.precisions;exps=[0] if args.quick else args.norm_exponents
    prev_env=None
    if args.from_npz and (OUT/'comparison_results.json').exists():
        prev_env=json.loads((OUT/'comparison_results.json').read_text(encoding='utf-8')).get('extra',{}).get('environment')
    cur_env={"python":sys.version,"platform":platform.platform(),"numpy":np.__version__,"scipy":scipy.__version__,"mpmath":mp.__version__,"longdouble_significand_bits":np.finfo(np.longdouble).nmant+1,"finite_model_arithmetic":"double-double (~106 bits)" if np.finfo(np.longdouble).nmant+1<64 else f"longdouble ({np.finfo(np.longdouble).nmant+1} bits)","reference_decimal_digits":100,"seed_rule":"20261116+n"}
    if prev_env is not None:
        cur_env["recorded_trajectory_environment"]=prev_env.get("recorded_trajectory_environment",prev_env)
    legacy_path=OUT.parent/'legacy_ga'/'comparison_results.json'
    if args.from_npz and legacy_path.exists():
        ga_env=json.loads(legacy_path.read_text())['extra']['environment']
        cur_env['recorded_trajectory_environment']=ga_env.get('recorded_trajectory_environment',ga_env)
        cur_env['preceding_GA_analysis_environment']=ga_env
    extra['environment']=cur_env
    extra['certificate_model']='norm-preserving correction: ||E||_F; spectral_check retains original zero-block B for comparison'
    extra['input_spectrum']='(1,...,n-2,2n,4n)/(4n)';extra['ghost_threshold_relative']=1e-4
    for family in ['diagonal','hadamard']:
      for n in ns:
       for p in ps:
        baseraw=basealpha=basebeta=None
        for exponent in exps:
            tag=f'{family}_n{n}_p{p}_e{exponent}'
            if args.from_npz:
                z=np.load(OUT/(tag+'.npz'))
                A,q0,lam,V,raw,al,be=z['A'],z['q0'],z['eigenvalues'],z['eigenvectors'],z['raw'],z['alpha'],z['beta']
            else:
                A,q0,lam,V=problem(n,family,exponent);input_A=A.copy();run=lanczos_inexact(A,q0,2*n,p);A,raw,al,be=run.arrays()
                if not np.array_equal(A,input_A):raise ValueError('Increase precision: this sweep requires exact representation of its known-spectrum input; the general kernels also accept rounded matrices.')
                np.savez_compressed(OUT/(tag+'.npz'),A=A,q0=q0,eigenvalues=lam,eigenvectors=V,raw=raw,alpha=al,beta=be)
            model=finite_model(A,raw,al,be);rit=ritz_diagnostics(A,raw,al,be,lam,V);a=max(abs(lam));k=len(al)
            ref=lanczos_exact(A,raw[:,0],dps=100);rd=ref_diagnostics(ref,lam);ctx=mp.mp.clone();ctx.dps=100
            coeff=float(max(abs(ctx.mpf(float(al[j]))-ref.alpha[j]) for j in range(n))/a)
            gram=np.linalg.norm(np.asarray(model['q'].T@model['q']-np.eye(k+1),dtype=float),2)
            rho=np.linalg.norm(abs(A),2)/a;u=2.**(-p);gamma=(n+2)*u/(1-(n+2)*u);eps=6*gamma*rho
            Ck=64*k*k*(1+4*np.sqrt(2/3)*k*(k+1));valid=(n+2)*u<=.01 and eps<=1/(100*k)
            row=dict(family=family,n=n,k=k,precision_bits=p,norm_exponent=exponent,norm_A=a,unit_roundoff=u,
                     gram_loss=float(gram),radius_F_relative=model['radius_frobenius']*np.sqrt(3)/2/a,radius_local_relative=model['radius_local']*np.sqrt(3)/2/a,
                     zero_block_radius_F_relative=model['radius_frobenius']/a,certificate_model='norm_preserving',
                     apriori_applicable=bool(valid),apriori_radius_relative=float(Ck*eps) if valid else None,
                     lift_orthogonality=model['lift_orthogonality'],lift_recurrence_relative=model['lift_recurrence']/a,
                     observation_error=model['observation_error'],compression_error_relative=model['compression_error']/a,
                     ghosts=rit['ghosts'],duplicate_pairs=rit['pairs'],minimum_duplicate_overlap=rit['minimum_overlap'],
                     minimum_overlap_bound=rit['minimum_overlap_bound'],coefficient_difference_A_relative=coeff,rho=float(rho),**rd)
            if exponent==0:
                cache[(family,n,p)]=(A,raw,al,be,lam,V,model);traj=[]
                for j in range(1,k+1):
                    qq=raw[:,:j]/np.linalg.norm(raw[:,:j],axis=0);rt=ritz_diagnostics(A,raw[:,:j+1],al[:j],be[:j],lam,V)
                    traj.append(dict(k=j,gram=float(np.linalg.norm(qq.T@qq-np.eye(j),2)),ghosts=rt['ghosts'],minimum_residual=float(min(rt['residuals'])),theta=rt['theta'].tolist()))
                extra[tag]={'trajectory':traj}
                if n<=16:extra[tag]['spectral_check']=spectral_check(model,lam,V)
                extra[tag]['reference_alpha']=[ctx.nstr(x,105) for x in ref.alpha]
                if p==24:
                    high=lanczos_exact(A,raw[:,0],dps=160)
                    err=max(abs(ctx.mpf(high.alpha[j])-ref.alpha[j]) for j in range(n))/a
                    extra[tag]['reference_100_160_alpha_difference']=ctx.nstr(err,25)
            if baseraw is not None:
                row['scale_equivariance_raw_max']=float(np.max(abs(raw-baseraw)))
                row['scale_equivariance_coeff_max']=float(max(np.max(abs(np.ldexp(al,-exponent)-basealpha)),np.max(abs(np.ldexp(be,-exponent)-basebeta))))
            else:
                baseraw=raw;basealpha=np.ldexp(al,-exponent);basebeta=np.ldexp(be,-exponent)
                row['scale_equivariance_raw_max']=0.;row['scale_equivariance_coeff_max']=0.
            rows.append(row);save_checkpoint(rows,extra,intervals)
            print(tag,'ghosts',row['ghosts'],'delta/a',f"{row['radius_F_relative']:.3e}",flush=True)
    extra['numpy_backend']=[]
    for n in ns:
      for p in ([24] if args.quick else [24,53]):
        if args.from_npz:
            z=np.load(OUT/f'native_hadamard_n{n}_p{p}.npz')
            A,q0,lam,V,raw,al,be=z['A'],z['q0'],z['eigenvalues'],z['eigenvectors'],z['raw'],z['alpha'],z['beta']
        else:
            A,q0,lam,V=problem(n,'hadamard');run=lanczos_inexact(A,q0,2*n,p,backend='numpy');A,raw,al,be=run.arrays()
            np.savez_compressed(OUT/f'native_hadamard_n{n}_p{p}.npz',A=A,q0=q0,eigenvalues=lam,eigenvectors=V,raw=raw,alpha=al,beta=be)
        model=finite_model(A,raw,al,be);rr=ritz_diagnostics(A,raw,al,be,lam,V)
        extra['numpy_backend'].append(dict(n=n,p=p,ghosts=rr['ghosts'],radius_relative=model['radius_frobenius']*np.sqrt(3)/2,gram_loss=float(np.linalg.norm(np.asarray(model['q'].T@model['q']-np.eye(2*n+1),dtype=float),2))))
    extra['lifted_reference']=[]
    for family in ['diagonal','hadamard']:
        if (family,8,24) not in cache:continue
        A,raw,al,be,lam,V,model=cache[(family,8,24)]
        result=lifted_reference(A,raw,al,be,dps=100);result.update(family=family,n=8,p=24,k=16);extra['lifted_reference'].append(result)
        print('lifted reference',family,result,flush=True);save_checkpoint(rows,extra,intervals)
    n_mix=8 if args.quick else 16
    sched=[24]*n_mix+[53]*n_mix
    if args.from_npz:
        z=np.load(OUT/f'mixed_diagonal_n{n_mix}.npz')
        AA,q0,lam,V,raw,al,be=z['A'],z['q0'],z['eigenvalues'],z['eigenvectors'],z['raw'],z['alpha'],z['beta']
    else:
        A,q0,lam,V=problem(n_mix,'diagonal')
        run=lanczos_inexact(A,q0,2*n_mix,sched);AA,raw,al,be=run.arrays()
        np.savez_compressed(OUT/f'mixed_diagonal_n{n_mix}.npz',A=AA,q0=q0,eigenvalues=lam,eigenvectors=V,raw=raw,alpha=al,beta=be)
    model=finite_model(AA,raw,al,be);rr=ritz_diagnostics(AA,raw,al,be,lam,V)
    extra['mixed_precision']={'n':n_mix,'schedule':sched,'ghosts':rr['ghosts'],'radius_relative':model['radius_frobenius']*np.sqrt(3)/2}
    if not args.skip_interval:
      keys=[(fam,8,p) for fam in ['diagonal','hadamard'] for p in ps if (fam,8,p) in cache]
      if not args.quick:keys += [key for key in [('diagonal',16,24),('diagonal',32,24)] if key in cache]
      for key in keys:
        family,n,p=key;A,raw,al,be,lam,V,model=cache[key]
        print('interval start',key,flush=True);res=interval_radius(A,raw,al,be,dps=50)
        res.update(family=family,n=n,p=p,k=2*n,diagnostic_radius=model['radius_frobenius']*np.sqrt(3)/2)
        delta=Fraction(res['certified_radius_fraction']);r=delta*Fraction(5,4)
        res['continuous_radius_fraction']=str(r);res['continuous_full_width']=float(2*r)
        res['bands_disjoint']=bool(2*r<Fraction(float(min(np.diff(lam)))))
        res['exact_obstruction']=exact_multiband_obstruction(raw,al,be,lam,r,family=family)
        if family=='diagonal':res['single_band_top_obstruction']=exact_polynomial_obstruction(raw,al,be,lam[-1],n-1,1.,r)
        intervals.append(res);save_checkpoint(rows,extra,intervals);print('interval done',key,res['certified_radius'],flush=True)
    extra['elapsed_seconds']=time.time()-start;save_checkpoint(rows,extra,intervals)
    print('Completed',len(rows),'main cases in',round(time.time()-start,1),'seconds',flush=True)

def parse_args_and_validate(parser):
    args=parser.parse_args()
    exps=[0] if args.quick else args.norm_exponents
    ps=[24] if args.quick else args.precisions
    if 0 not in exps:parser.error('--norm-exponents must include 0 for certificate comparisons')
    if not ps:parser.error('At least one precision is required')
    if any(n<4 or n&(n-1) for n in args.sizes):parser.error('sizes must be powers of two >=4')
    if min(ps)<4 or max(ps)>53:parser.error('The NPZ comparison driver requires 4 <= p <= 53; the kernel itself supports higher p')
    return args

if __name__=='__main__':main()
