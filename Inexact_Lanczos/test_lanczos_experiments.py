"""Tests of mathematical invariants and arithmetic/projection behavior."""
from fractions import Fraction
import unittest
import mpmath as mp
import numpy as np
from lanczos_experiments import (
    exact_multiband_obstruction,
    exact_polynomial_obstruction,
    finite_model,
    interval_radius,
    lanczos_exact,
    lanczos_inexact,
    lifted_reference,
    problem,
    projection,
    reduced_perturbation_norms,
    reduced_interval_radius,
    high_precision_model,
    ritz_diagnostics,
)
class TestLanczos(unittest.TestCase):
    def test_exact_reference_and_breakdown(self):
        A=np.diag([1.,2.,7.]);r=lanczos_exact(A,[1.,2.,3.],dps=80)
        self.assertEqual(len(r.alpha),3);self.assertEqual(r.Q.cols,3)
        self.assertLess(float(r.orthogonality),1e-75);self.assertLess(float(r.recurrence_residual),1e-74)
        e=lanczos_exact(A,[0.,1.,0.],dps=80)
        self.assertEqual(len(e.alpha),1);self.assertEqual(e.termination,'near breakdown')
        with self.assertRaises(ValueError):lanczos_exact(A,[1.,2.],dps=50)
        with self.assertRaises(ValueError):lanczos_exact(A,[1.,2.,3.],steps=0,dps=50)
    def test_projection_maps(self):
        n,m=3,4;rng=np.random.default_rng(1);x=rng.normal(size=(n*m,5));p=projection(x,n,m,'oblique')
        np.testing.assert_allclose(projection(p,n,m,'oblique'),p,atol=1e-15)
        y=rng.normal(size=(n*(m+1),5));p=projection(y,n,m,'balanced_orthogonal')
        np.testing.assert_allclose(projection(p,n,m,'balanced_orthogonal'),p,atol=1e-15)
        np.testing.assert_allclose(p.T@(y-p),0,atol=3e-15)
    def test_scale_and_precision(self):
        A,q,*_=problem(8);r=lanczos_inexact(A,q,16,24);s=lanczos_inexact(A*2**20,q,16,24)
        _,v,a,b=r.arrays();_,w,aa,bb=s.arrays();np.testing.assert_array_equal(v,w)
        np.testing.assert_array_equal(a,aa/2**20);np.testing.assert_array_equal(b,bb/2**20)
        for backend in ('software','numpy'):
            t=lanczos_inexact(A,q,16,24,backend)
            self.assertEqual(t.Q.shape if isinstance(t.Q,np.ndarray) else (t.Q.rows,t.Q.cols),(8,17))
        t=lanczos_inexact(A,q,16,[24]*8+[53]*8);self.assertEqual(len(t.alpha),16)
        ctx=mp.mp.clone();ctx.prec=100
        A_hi=ctx.matrix([[ctx.mpf(1)/3,ctx.mpf(0)],[ctx.mpf(0),ctx.mpf(2)/3]])
        q_hi=[ctx.mpf(1),ctx.mpf(1)/7]
        hi_run=lanczos_inexact(A_hi,q_hi,2,precision_bits=80)
        self.assertLess(float(abs(hi_run.A[0,0]-ctx.mpf(1)/3)),1e-23)
    def test_lift_and_certificate(self):
        A,q,*_=problem(4);r=lanczos_inexact(A,q,8,24);a,v,al,be=r.arrays();model=finite_model(a,v,al,be)
        for key in ['lift_orthogonality','observation_error','lift_recurrence','compression_error']:
            self.assertLess(model[key],1e-15)
        vec1d=model['Uplus'][:,0]
        applied1d=model['apply'](vec1d)
        self.assertEqual(applied1d.shape,vec1d.shape)
        np.testing.assert_allclose(applied1d,model['apply'](vec1d[:,None])[:,0],atol=1e-15)
        exact_zero=interval_radius(np.array([[0.,1.],[1.,0.]]),np.eye(2),[0.],[1.],40)
        self.assertEqual(exact_zero['certified_radius'],0.)
        cert=interval_radius(a,v,al,be,40,correction='zero_block')
        self.assertLess(model['radius_frobenius'],cert['certified_radius']*(1+1e-10))
        red=reduced_perturbation_norms(a,v,al,be)
        self.assertAlmostEqual(red['diagnostic_zero_block_2_over_sqrt3_E_F'],model['radius_frobenius'],places=14)
        self.assertLessEqual(red['diagnostic_norm_Delta_zero_block_2'],red['diagnostic_zero_block_sigma_rho']*(1+1e-13))
        self.assertLessEqual(red['diagnostic_norm_Delta_zero_block_2'],red['diagnostic_zero_block_2_over_sqrt3_E_2']*(1+1e-13))
        obs=exact_polynomial_obstruction([[3.,0.]],[1.],[1.],0.,0,10.,'0.3')
        self.assertGreaterEqual(obs['log10_lower'],0)
        Ah,qh,lamh,_=problem(4,'hadamard');rh=lanczos_inexact(Ah,qh,8,24);_,vh,alh,beh=rh.arrays()
        mb_h=exact_multiband_obstruction(vh,alh,beh,lamh,'0.001',family='hadamard')
        self.assertGreater(mb_h['log10_lower'],0)
        with self.assertRaises(TypeError):
            exact_polynomial_obstruction([[3.,0.]],[1.],[1.],0.,0,10.,0.3)
        rd1=ritz_diagnostics([[2.]],[[1.,1.]],[2.],[0.5],np.array([2.]),np.array([[1.]]))
        self.assertEqual(rd1['ghosts'],0);self.assertAlmostEqual(rd1['sine'][0],0.0)
    def test_independent_lifted_run(self):
        A,q,*_=problem(4);r=lanczos_inexact(A,q,7,24);a,v,al,be=r.arrays();result=lifted_reference(a,v,al,be,70)
        self.assertLess(float(result['projection_error']),1e-50);self.assertLess(float(result['beta_error_relative']),1e-50)
        r80=lanczos_inexact([[Fraction(1,3),0],[0,Fraction(2,3)]],[1,Fraction(1,7)],3,80)
        res80=lifted_reference(r80.A,r80.Q,r80.alpha,r80.beta,110)
        self.assertLess(float(res80['alpha_error_relative']),1e-80)
    def test_reject_nonsymmetric(self):
        with self.assertRaises(ValueError):lanczos_inexact([[1,2],[0,3]],[1,1],3)
        with self.assertRaises(ValueError):lanczos_exact([[1,2],[0,3]],[1,1])
    def test_reduced_binary64_inputs_against_intervals(self):
        for family in ['diagonal','hadamard']:
            A,q,*_=problem(8,family);run=lanczos_inexact(A,q,16,53)
            a,v,al,be=run.arrays();red=reduced_perturbation_norms(a,v,al,be,dps=80)
            full=interval_radius(a,v,al,be,60);small=reduced_interval_radius(a,v,al,be,60)
            self.assertEqual(full['certified_radius_fraction'],small['certified_radius_fraction'])
            mid=(Fraction(full['lower_fraction'])+Fraction(full['upper_fraction']))/2
            rel=abs(Fraction(red['diagnostic_norm_E_frobenius'])/mid-1)
            self.assertLess(rel,Fraction(1,10**14))
            self.assertIn('diagnostic_psd_roundoff_adjustment',red)
    def test_norm_optimal_operator(self):
        A,q,*_=problem(4);run=lanczos_inexact(A,q,6,24);a,v,al,be=run.arrays()
        mod=high_precision_model(a,v,al,be,dps=85);ctx=mod['ctx'];U=mod['Uplus'];n,m=4,7
        B=mod['apply'](ctx.eye(n*m));A0=ctx.matrix(n*m)
        for j in range(m):
            for i in range(n):
                for h in range(n):A0[j*n+i,j*n+h]=ctx.mpf(float(a[i,h]))
        delta=B-A0;dn=max(abs(x) for x in ctx.eigsy(delta,eigvals_only=True));en=ctx.mpf(mod['diagnostic_norm_E_2'])
        self.assertLess(float(abs(dn/en-1)),1e-25)
        self.assertLess(float(ctx.norm(delta*U[:,:6]+mod['E'])),1e-75)
        self.assertLess(float(ctx.norm(B-B.T)),1e-75)
    def test_input_context_and_range(self):
        from lanczos_experiments import _to_mpf,_exact_rat,_two_prod
        ctx=mp.mp.clone();ctx.prec=80;before=mp.mp.prec
        value=Fraction(2**200+7,2**191+3);_to_mpf(ctx,value)
        self.assertEqual(mp.mp.prec,before)
        hi=ctx.mpf(1)+ctx.power(2,-70)
        self.assertNotEqual(_exact_rat(hi),Fraction(float(hi)))
        for q in [[1e308,1e308],[1e-300,1e-300]]:
            rr=lanczos_inexact(np.diag([1.,2.]),q,2,53,'numpy')
            self.assertGreater(np.linalg.norm(rr.arrays()[1][:,0]),.99)
        for a,b in [(np.finfo(float).max,.5),(np.finfo(float).max,1e-308),(1e200,1e100)]:
            ph,pl=_two_prod(a,b)
            self.assertEqual(float(Fraction(float(a))*Fraction(float(b))-Fraction(float(ph))),float(pl))
        for family in ['diagonal','hadamard']:
            aa,q0,*_=problem(4,family);run=lanczos_inexact(aa,q0,8,53)
            aa,v,al,be=run.arrays();dd=finite_model(aa,v,al,be,dtype='dd')
            red=reduced_perturbation_norms(aa,v,al,be,dps=80)
            self.assertLess(abs(dd['radius_frobenius']/red['diagnostic_zero_block_2_over_sqrt3_E_F']-1),1e-13)
        for bad in [24.5,True,[24,24.5]]:
            with self.assertRaises(ValueError):lanczos_inexact(np.eye(2),[1,1],2,bad)
        with self.assertRaises(ValueError):lanczos_exact(None,[1,1],1,matvec=lambda c,x:[1],dimension=2)
        with self.assertRaises(ValueError):exact_multiband_obstruction([[1,0],[0,1]],[0],[1],[0,1],'1')
        with self.assertRaises(ValueError):interval_radius(np.eye(2),np.zeros((2,2)),[1],[1])
        with self.assertRaises(ValueError):interval_radius(np.eye(2),np.eye(2),[1],[0])
if __name__=='__main__':unittest.main()
