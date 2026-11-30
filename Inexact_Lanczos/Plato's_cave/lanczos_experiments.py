"""Lanczos comparison kernels and the report's finite observation/projection.

NumPy/SciPy provide storage and diagnostics; mpmath provides explicit binary
precision and a fixed high-precision reference. 'exact' in lanczos_exact means
an approximation to exact arithmetic, not symbolic arithmetic. No global
mpmath precision is modified. All matrices are real symmetric.
"""
from dataclasses import dataclass
from fractions import Fraction
import numpy as np
import mpmath as mp
from scipy.linalg import eigh_tridiagonal, hadamard


@dataclass
class LanczosRun:
    A: object
    Q: object
    alpha: object
    beta: object
    precision_bits: object
    termination: str
    reorthogonalized: bool
    orthogonality: str = ''
    recurrence_residual: str = ''

    def arrays(self):
        """Binary64 export, exact for our software runs with p <= 53."""
        def arr(x):
            if x is None:return None
            if isinstance(x, np.ndarray): return x.astype(float)
            return np.array(x.tolist(), dtype=float)
        return arr(self.A), arr(self.Q), np.array([float(x) for x in self.alpha]), np.array([float(x) for x in self.beta])


def _is_mp_matrix(X):
    return hasattr(X, 'rows') and hasattr(X, 'cols')


def _to_mpf(ctx, x):
    if isinstance(x, (bool, complex, np.complexfloating)) or hasattr(x, '_mpc_'):
        raise ValueError('Real numeric inputs required')
    if hasattr(x, '_mpf_'):
        sign, man, exp, _ = x._mpf_
        if man == 0 and exp != 0:
            raise ValueError('Inputs must be finite')
        return +ctx.ldexp(ctx.mpf((-1 if sign else 1) * int(man)), int(exp))
    if isinstance(x, Fraction):
        # Exact integer ratio, rounded once into this PRIVATE context.
        return ctx.make_mpf(mp.libmp.from_rational(x.numerator, x.denominator,
                                                 ctx.prec, mp.libmp.round_nearest))
    if isinstance(x, (int, np.integer)):
        return +ctx.mpf(int(x))
    if isinstance(x, (float, np.floating)):
        if not np.isfinite(x):
            raise ValueError('Inputs must be finite')
        if isinstance(x, np.longdouble) and np.finfo(np.longdouble).nmant + 1 > 53:
            m, e = np.frexp(x)
            bits = np.finfo(np.longdouble).nmant + 1
            return +ctx.ldexp(ctx.mpf(int(np.ldexp(m, bits))), int(e) - bits)
        return +ctx.mpf(float(x))
    val = +ctx.mpf(x)
    if not ctx.isfinite(val):
        raise ValueError('Inputs must be finite')
    return val


def _extract_2d(A):
    if _is_mp_matrix(A):
        rows = [[A[i, j] for j in range(A.cols)] for i in range(A.rows)]
    elif isinstance(A, np.ndarray):
        if A.ndim != 2:
            raise ValueError('A must be square and q0 must have matching size')
        rows = [[A[i, j] for j in range(A.shape[1])] for i in range(A.shape[0])]
    elif isinstance(A, (list, tuple)):
        if not A or any(not isinstance(r, (list, tuple, np.ndarray)) for r in A):
            raise ValueError('A must be a 2D square matrix')
        rows = [list(r) for r in A]
    else:
        raise ValueError('Unsupported matrix type for A')
    n = len(rows)
    if n < 1 or any(len(r) != n for r in rows):
        raise ValueError('A must be square and q0 must have matching size')
    return rows


def _extract_1d(q0):
    if _is_mp_matrix(q0):
        if 1 not in (q0.rows, q0.cols):
            raise ValueError('q0 must be a 1D vector')
        return [q0[k] for k in range(len(q0))]
    if isinstance(q0, np.ndarray):
        if q0.ndim != 1:
            raise ValueError('q0 must be a 1D vector')
        return [x for x in q0.reshape(-1)]
    if isinstance(q0, (list, tuple)):
        if any(isinstance(x, (list, tuple, np.ndarray)) for x in q0):
            raise ValueError('q0 must be a 1D vector')
        return list(q0)
    raise ValueError('Unsupported vector type for q0')


def _matrix(ctx, A):
    rows = _extract_2d(A)
    n = len(rows)
    M = ctx.matrix(n, n)
    for i, row in enumerate(rows):
        for j, v in enumerate(row):
            M[i, j] = _to_mpf(ctx, v)
    return M


def _matrix_rect(ctx, X):
    if _is_mp_matrix(X):
        rows = [[X[i, j] for j in range(X.cols)] for i in range(X.rows)]
    elif isinstance(X, np.ndarray):
        if X.ndim != 2:
            raise ValueError('Expected a 2D matrix')
        rows = [[X[i, j] for j in range(X.shape[1])] for i in range(X.shape[0])]
    else:
        rows = [list(r) for r in X]
    M = ctx.matrix(len(rows), len(rows[0]))
    for i, row in enumerate(rows):
        for j, v in enumerate(row):
            M[i, j] = _to_mpf(ctx, v)
    return M


def _dot(ctx, a, b):
    # Deliberately round every product and addition; do NOT use ctx.fsum.
    s = ctx.mpf(0)
    for x, y in zip(a, b): s = s + x*y
    return s


def _matvec(ctx, A, x):
    return [_dot(ctx, [A[i,j] for j in range(A.cols)], x) for i in range(A.rows)]


def _norm(ctx, x): return ctx.sqrt(_dot(ctx, x, x))


def _positive_integer(x, name, minimum=1):
    if isinstance(x, bool) or not isinstance(x, (int, np.integer)) or x < minimum:
        raise ValueError(f'{name} must be an integer >= {minimum}')
    return int(x)


def _native_normalize(x):
    """Scaled native normalization; reject a nonrepresentable returned norm."""
    if not np.all(np.isfinite(x)) or not np.any(x):
        raise FloatingPointError('Normalization requires a finite nonzero vector')
    scale = np.max(np.abs(x))
    scaled = x / scale
    length = np.sqrt(np.dot(scaled, scaled))
    norm = scale * length
    if not np.isfinite(norm) or norm <= 0:
        raise FloatingPointError('Vector norm is not representable in target dtype')
    q = scaled / length
    if not np.all(np.isfinite(q)) or not np.any(q):
        raise FloatingPointError('Invalid normalized vector')
    return norm, q


def _validate(A, q0, steps):
    if isinstance(steps, bool) or not isinstance(steps, (int, np.integer)) or steps < 1:
        raise ValueError('Nonzero q0 and positive steps required')
    rows = _extract_2d(A)
    q_list = _extract_1d(q0)
    n = len(rows)
    if len(q_list) != n:
        raise ValueError('A must be square and q0 must have matching size')
    check_ctx = mp.mp.clone()
    check_ctx.prec = 256
    for row in rows:
        for v in row: _to_mpf(check_ctx, v)
    q_mp = [_to_mpf(check_ctx, v) for v in q_list]
    for i in range(n):
        for j in range(i):
            if rows[i][j] != rows[j][i]:
                raise ValueError('A must be exactly symmetric as stored')
    if not any(v != 0 for v in q_list) or not any(v != 0 for v in q_mp):
        raise ValueError('Nonzero q0 and positive steps required')
    return rows, q_list


def lanczos_inexact(A, q0, steps, precision_bits=24, backend='software'):
    """Three-term Lanczos WITHOUT reorthogonalization.

    software: p-bit nearest-rounded scalar operations with unbounded exponent,
    using sequential dense dot products. precision_bits is an integer or a
    sequence of length steps. A is rounded once at the first precision; when
    precision changes the stored vectors and scalar state are rounded again.
    Subsequent products use that fixed stored A, rounded at each operation.
    numpy: precision_bits=24 or 53 selects float32 or float64; BLAS reduction
    order is implementation dependent. The suite uses software for its main
    sweep and records native NumPy runs separately.
    """
    rows, q_list = _validate(A, q0, steps)
    steps = int(steps)
    if backend == 'numpy':
        if isinstance(precision_bits, bool) or not isinstance(precision_bits, (int, np.integer)) or precision_bits not in (24, 53):
            raise ValueError('NumPy backend supports fixed 24 or 53 bits')
        typ = np.float32 if precision_bits == 24 else np.float64
        a = np.asarray(rows, dtype=typ)
        q = np.asarray(q_list, dtype=typ).copy()
        if not np.all(np.isfinite(a)) or not np.all(np.isfinite(q)) or not np.any(q):
            raise ValueError('Inputs must be finite and nonzero in target NumPy dtype')
        if not np.array_equal(a, a.T):
            raise ValueError('A must be symmetric in target NumPy dtype')
        # Preserve the recorded native reduction when it is safe; rescale only
        # when the straightforward norm calculation is outside its range.
        with np.errstate(over='ignore', under='ignore', invalid='ignore'):
            qn=np.sqrt(np.dot(q,q))
        if np.isfinite(qn) and qn>0:
            q=q/qn
        else:
            _,q=_native_normalize(q)
        if not np.all(np.isfinite(q)) or not np.any(q):
            raise FloatingPointError('Invalid initial normalization')
        prev=np.zeros_like(q); b=typ(0)
        qs=[q.copy()]; aa=[]; bb=[]; reason='requested steps'
        for j in range(steps):
            w=a@q-b*prev; al=np.dot(q,w); z=w-al*q
            if not np.all(np.isfinite(z)) or not np.isfinite(al):
                raise FloatingPointError('overflow/invalid Lanczos recurrence')
            with np.errstate(over='ignore', under='ignore', invalid='ignore'):
                bn=np.sqrt(np.dot(z,z))
            next_q=None
            if not np.isfinite(bn) or (bn==0 and np.any(z)):
                bn,next_q=_native_normalize(z)
            aa.append(al); bb.append(bn)
            if bn == 0: reason='zero beta'; break
            prev,q,b=q,z/bn if next_q is None else next_q,bn
            if not np.all(np.isfinite(q)) or not np.any(q):
                raise FloatingPointError('Invalid Lanczos normalization')
            qs.append(q.copy())
        return LanczosRun(a,np.array(qs).T,aa,bb,precision_bits,reason,False)
    if backend != 'software': raise ValueError('Unknown backend')
    ps=[_positive_integer(precision_bits,'precision_bits',4)]*steps if np.isscalar(precision_bits) else [_positive_integer(p,'precision_bits',4) for p in precision_bits]
    if len(ps)!=steps or min(ps)<4: raise ValueError('Need one precision >=4 per step')
    ctx=mp.mp.clone();ctx.prec=int(ps[0])
    n=len(rows);a=ctx.matrix(n,n)
    for i in range(n):
        for j in range(n): a[i,j]=_to_mpf(ctx,rows[i][j])
    q=[_to_mpf(ctx,x) for x in q_list]; qn=_norm(ctx,q)
    if not qn: raise ValueError('Nonzero q0 required at initial precision')
    q=[v/qn for v in q]
    prev=[ctx.mpf(0)]*len(q); b=ctx.mpf(0); qs=[q[:]];aa=[];bb=[];reason='requested steps'
    for j,p in enumerate(ps):
        ctx.prec=int(p)
        q=[+x for x in q];prev=[+x for x in prev];b=+b
        w=[x-b*y for x,y in zip(_matvec(ctx,a,q),prev)]
        al=_dot(ctx,q,w);z=[x-al*y for x,y in zip(w,q)];bn=_norm(ctx,z)
        aa.append(al);bb.append(bn)
        if not bn: reason='zero beta';break
        prev,q,b=q,[x/bn for x in z],bn;qs.append(q[:])
    Q=ctx.matrix(len(q),len(qs))
    for j,col in enumerate(qs):
        for i,v in enumerate(col):Q[i,j]=v
    return LanczosRun(a,Q,aa,bb,ps,reason,False)


def lanczos_exact(A, q0, steps=None, dps=100, matvec=None, dimension=None):
    """Fixed dps reference Lanczos, two passes of full modified Gram-Schmidt.

    A may be an mpmath matrix; matvec/ dimension optionally supplies an operator.
    At most dimension independent vectors are returned. Near breakdown uses
    100*dimension*2**(-ctx.prec)*max(1, ||A||_infinity) for a dense A;
    for operator mode the scale is estimated from the first product, and all
    discarded beta values are retained. No artificial restart is performed.
    """
    if steps is not None and (isinstance(steps, bool) or not isinstance(steps, (int, np.integer)) or steps < 1):
        raise ValueError('Positive steps required')
    ctx=mp.mp.clone();ctx.dps=_positive_integer(dps,'dps',15)
    if matvec is None:
        rows=_extract_2d(A);n=len(rows)
        for i in range(n):
            for j in range(i):
                if rows[i][j]!=rows[j][i]:
                    raise ValueError('Expected a real symmetric matrix')
        a=ctx.matrix(n,n)
        for i in range(n):
            for j in range(n): a[i,j]=_to_mpf(ctx,rows[i][j])
        mv=lambda x:_matvec(ctx,a,x)
        scale=max(sum(abs(a[i,j]) for j in range(n)) for i in range(n))
    else:
        n=_positive_integer(dimension,'dimension')
        def mv(x):
            result=list(matvec(ctx,x))
            if len(result)!=n:
                raise ValueError('matvec returned the wrong vector length')
            return [_to_mpf(ctx,v) for v in result]
        a=None;scale=None
    q_list=_extract_1d(q0)
    if len(q_list)!=n:
        raise ValueError('q0 must have length matching dimension of A')
    steps=min(n, n if steps is None else int(steps))
    q=[_to_mpf(ctx,x) for x in q_list];qn=_norm(ctx,q)
    if not qn:raise ValueError('Nonzero start required')
    q=[x/qn for x in q];prev=[ctx.mpf(0)]*n;b=ctx.mpf(0)
    qs=[q[:]];aa=[];bb=[];reason='requested steps'
    for j in range(steps):
        aq=mv(q)
        if scale is None:scale=max(ctx.mpf(1),_norm(ctx,aq))
        w=[x-b*y for x,y in zip(aq,prev)];al=_dot(ctx,q,w)
        z=[x-al*y for x,y in zip(w,q)]
        for _ in range(2):
            for old in qs:
                h=_dot(ctx,old,z);z=[x-h*y for x,y in zip(z,old)]
        bn=_norm(ctx,z);aa.append(al);bb.append(bn)
        tol=100*n*ctx.power(2,-ctx.prec)*max(1,scale)
        if bn<=tol or j+1==n:
            reason='dimension reached' if j+1==n else 'near breakdown';break
        prev,q,b=q,[x/bn for x in z],bn;qs.append(q[:])
    Q=ctx.matrix(n,len(qs))
    for j,col in enumerate(qs):
        for i,v in enumerate(col):Q[i,j]=v
    gram=Q.T*Q-ctx.eye(Q.cols)
    orth=ctx.sqrt(sum(x*x for x in gram))
    # Include full-orthogonalization corrections in the measured residual.
    err=ctx.mpf(0)
    for j in range(len(aa)):
        aq=mv(qs[j])
        for i in range(n):
            e=aq[i]-aa[j]*qs[j][i]
            if j:e-=bb[j-1]*qs[j-1][i]
            if j+1<len(qs):e-=bb[j]*qs[j+1][i]
            err+=e*e
    return LanczosRun(a,Q,aa,bb,ctx.prec,reason,True,ctx.nstr(orth,25),ctx.nstr(ctx.sqrt(err),25))


def projection(x, n, blocks, mode='sum'):
    """Apply the precise finite maps in Sections 5.1--5.2, without a dense P.

    x has leading dimension n*blocks, or n*(blocks+1) for balanced modes.
    sum: D x = sum(blocks), physical coordinates.
    orthogonal: J* x = sum(blocks)/sqrt(blocks), physical coordinates.
    oblique: P0 x = (sum(blocks),0,...,0), ambient coordinates; idempotent.
    balanced: J_b* x = (sum(first blocks)/sqrt(blocks)+last)/sqrt(2).
    balanced_orthogonal: J_b J_b* x, ambient orthogonal projection.
    These maps recover NORMALIZED recorded columns. They are not the
    continuous exact-band projector of Theorem 8.1.
    """
    x=np.asarray(x);was_vector=x.ndim==1
    if was_vector:x=x[:,None]
    extra=int(mode in ('balanced','balanced_orthogonal'))
    if x.shape[0] != n*(blocks+extra):raise ValueError('Wrong ambient dimension')
    xx=x.reshape(blocks+extra,n,-1);s=xx[:blocks].sum(axis=0)
    if mode=='sum':out=s
    elif mode=='orthogonal':out=s/np.sqrt(blocks)
    elif mode=='oblique':
        out=np.zeros_like(x);out[:n]=s
    elif extra:
        y=(s/np.sqrt(blocks)+xx[-1])/np.sqrt(2)
        out=y if mode=='balanced' else np.vstack([y/np.sqrt(2*blocks)]*blocks+[y/np.sqrt(2)])
    else:raise ValueError('Unknown projection mode')
    return out[:,0] if was_vector else out


def _two_sum(a, b):
    s = a + b
    v = s - a
    return s, (a - (s - v)) + (b - v)


def _two_prod(a, b):
    # Split bounded mantissas, then rescale the product error once. Splitting
    # full-size operands can overflow even when the final product is finite.
    with np.errstate(over='ignore',invalid='ignore',under='ignore'):
        p = a * b
    if not np.all(np.isfinite(p)):
        raise ArithmeticError('Double-double product overflow: rescale inputs')
    am,ae=np.frexp(a);bm,be=np.frexp(b)
    ca=134217729.0*am;cb=134217729.0*bm
    ahi=ca-(ca-am);alo=am-ahi;bhi=cb-(cb-bm);blo=bm-bhi
    pm=am*bm
    err=((ahi*bhi-pm)+ahi*blo+alo*bhi)+alo*blo
    expo=ae+be
    err+=(pm-np.ldexp(p,-expo))
    return p, np.ldexp(err,expo)


def _dd_add(ah, al, bh, bl):
    sh, sl = _two_sum(ah, bh)
    return _two_sum(sh, sl + (al + bl))


def _dd_mul(ah, al, bh, bl):
    ph, pl = _two_prod(ah, bh)
    return _two_sum(ph, pl + (ah * bl + al * bh))


def _dd_div(ah, al, bh, bl):
    safe_b = np.where(bh == 0.0, 1.0, bh)
    qh = np.where(bh == 0.0, 0.0, ah / safe_b)
    th, tl = _dd_mul(qh, 0.0, bh, bl)
    rh, rl = _dd_add(ah, al, -th, -tl)
    ql = np.where(bh == 0.0, 0.0, (rh + rl) / safe_b)
    return _two_sum(qh, ql)


def _dd_sqrt(ah, al):
    xh = np.sqrt(ah)
    th, tl = _two_prod(xh, xh)
    rh, rl = _dd_add(ah, al, -th, -tl)
    denom = np.where(xh == 0.0, 1.0, 2.0 * xh)
    xl = np.where(xh == 0.0, 0.0, (rh + rl) / denom)
    return _two_sum(xh, xl)


def _dd_matmul(Ah, Al, Bh, Bl):
    m, k = Ah.shape
    n = Bh.shape[1]
    Ch = np.zeros((m, n), dtype=np.float64)
    Cl = np.zeros((m, n), dtype=np.float64)
    for t in range(k):
        ph, pl = _dd_mul(Ah[:, t:t+1], Al[:, t:t+1], Bh[t:t+1, :], Bl[t:t+1, :])
        Ch, Cl = _dd_add(Ch, Cl, ph, pl)
    return Ch, Cl


def _dd_frobenius(Ah, Al):
    sh, sl = 0.0, 0.0
    ph, pl = _dd_mul(Ah, Al, Ah, Al)
    for vh, vl in zip(ph.ravel(), pl.ravel()):
        sh, sl = _dd_add(sh, sl, float(vh), float(vl))
    rh, rl = _dd_sqrt(sh, sl)
    return float(rh + rl)


def _to_dd(X):
    if isinstance(X, np.ndarray) and np.issubdtype(X.dtype, np.floating) and X.dtype.itemsize <= 8:
        arr = X.astype(np.float64)
        return arr, np.zeros_like(arr, dtype=np.float64)
    ctx = mp.mp.clone()
    ctx.prec = 128
    if _is_mp_matrix(X):
        rows = [[_to_mpf(ctx, X[i, j]) for j in range(X.cols)] for i in range(X.rows)]
        hi = np.array([[float(v) for v in r] for r in rows], dtype=np.float64)
        lo = np.array([[float(v - ctx.mpf(float(v))) for v in r] for r in rows], dtype=np.float64)
        return hi, lo
    arr_obj = np.asarray(X, dtype=object)
    flat = [_to_mpf(ctx, v) for v in arr_obj.ravel()]
    hi = np.array([float(v) for v in flat], dtype=np.float64).reshape(arr_obj.shape)
    lo = np.array([float(v - ctx.mpf(float(v))) for v in flat], dtype=np.float64).reshape(arr_obj.shape)
    return hi, lo


def finite_model(A, raw, alpha, beta, dtype=np.longdouble):
    """Original GA ZERO-BLOCK correction and diagnostic finite lift.

    Extended-precision arithmetic reduces diagnostic cancellation at p=53:
    native longdouble is used when it provides >=64 significand bits, and
    binary64 double-double (~106 significand bits) is used automatically on
    platforms where longdouble is 53-bit binary64 (or when dtype='dd').
    Double-double assumes finite intermediate sums/products; product overflow
    raises an error, and underflow can lose the low component. Rescale extreme
    inputs or use high_precision_model. The double-double import uses binary64
    components; use the exact-import high-precision/interval routines for
    arbitrary rational/mpf inputs. Neither this computation nor scipy
    eigenanalysis is an outward certificate.
    """
    _recorded_inputs(A,raw,alpha,beta)
    use_dd = (dtype == 'dd') or (
        np.dtype(dtype) == np.dtype(np.longdouble) and np.finfo(np.longdouble).nmant + 1 < 64
    )
    out_dtype = np.dtype(np.float64) if dtype == 'dd' else np.dtype(dtype)
    if use_dd:
        ah, al_m = _to_dd(A)
        vh, vl = _to_dd(raw)
        alh, all_ = _to_dd(alpha)
        beh, bel = _to_dd(beta)
        alh, all_ = alh.reshape(-1), all_.reshape(-1)
        beh, bel = beh.reshape(-1), bel.reshape(-1)
        n, m = vh.shape
        k = len(alh)
        if m != k + 1 or len(beh) != k or np.any(beh + bel <= 0):
            raise ValueError('Need a nonterminated k-step run')
        nh, nl = np.zeros(m), np.zeros(m)
        for i in range(n):
            ph, pl = _dd_mul(vh[i], vl[i], vh[i], vl[i])
            nh, nl = _dd_add(nh, nl, ph, pl)
        nh, nl = _dd_sqrt(nh, nl)
        qh, ql = _dd_div(vh, vl, nh[None, :], nl[None, :])
        Gh0, Gl0 = _dd_matmul(qh.T, ql.T, qh, ql)
        Rh, Rl = np.triu(Gh0, 1), np.triu(Gl0, 1)
        Ch, Cl = np.eye(m), np.zeros((m, m))
        for j in range(m):
            for i in range(j - 1, -1, -1):
                sh, sl = _dd_matmul(Rh[i:i+1, i+1:j+1], Rl[i:i+1, i+1:j+1], Ch[i+1:j+1, j:j+1], Cl[i+1:j+1, j:j+1])
                Ch[i, j], Cl[i, j] = -sh[0, 0], -sl[0, 0]
        Kh, Kl = _dd_add(np.eye(m), np.zeros((m, m)), -Ch, -Cl)
        Zh, Zl = _dd_matmul(qh, ql, Ch, Cl)
        b_h, b_l = [], []
        for _ in range(m):
            b_h.append(Zh.copy()); b_l.append(Zl.copy())
            Zh, Zl = _dd_matmul(Zh, Zl, Kh, Kl)
        Uph, Upl = np.vstack(b_h), np.vstack(b_l)
        Uh, Ul = Uph[:, :k], Upl[:, :k]
        Th = np.diag(alh) + np.diag(beh[:-1], 1) + np.diag(beh[:-1], -1)
        Tl = np.diag(all_) + np.diag(bel[:-1], 1) + np.diag(bel[:-1], -1)
        last_h = np.zeros((1, k)); last_l = np.zeros((1, k))
        last_h[0, -1], last_l[0, -1] = beh[-1], bel[-1]
        Tbh, Tbl = np.vstack([Th, last_h]), np.vstack([Tl, last_l])
        eh_list, el_list = [], []
        for zh, zl in zip(b_h, b_l):
            azh, azl = _dd_matmul(ah, al_m, zh[:, :k], zl[:, :k])
            zth, ztl = _dd_matmul(zh, zl, Tbh, Tbl)
            eh, el = _dd_add(azh, azl, -zth, -ztl)
            eh_list.append(eh); el_list.append(el)
        Eh, El = np.vstack(eh_list), np.vstack(el_list)
        Gh, Gl = _dd_matmul(Uh.T, Ul.T, Eh, El)
        Gh, Gl = _dd_add(0.5 * Gh, 0.5 * Gl, 0.5 * Gh.T, 0.5 * Gl.T)
        def _delta_dd(xh, xl):
            utx_h, utx_l = _dd_matmul(Uh.T, Ul.T, xh, xl)
            etx_h, etx_l = _dd_matmul(Eh.T, El.T, xh, xl)
            t1h, t1l = _dd_matmul(Eh, El, utx_h, utx_l)
            t2h, t2l = _dd_matmul(Uh, Ul, etx_h, etx_l)
            gh, gl = _dd_matmul(Gh, Gl, utx_h, utx_l)
            t3h, t3l = _dd_matmul(Uh, Ul, gh, gl)
            sh, sl = _dd_add(-t1h, -t1l, -t2h, -t2l)
            return _dd_add(sh, sl, t3h, t3l)
        def _apply_dd(xh, xl):
            xh3 = xh.reshape(m, n, -1); xl3 = xl.reshape(m, n, -1)
            oh, ol = [], []
            for r in range(m):
                bh_, bl_ = _dd_matmul(ah, al_m, xh3[r], xl3[r])
                oh.append(bh_); ol.append(bl_)
            dh, dl_ = _delta_dd(xh, xl)
            return _dd_add(np.vstack(oh), np.vstack(ol), dh, dl_)
        def delta(x):
            arr = np.asarray(x)
            was_vec = arr.ndim == 1
            xh, xl = _to_dd(arr[:, None] if was_vec else arr)
            yh, yl = _delta_dd(xh, xl)
            out = (yh + yl).astype(out_dtype)
            return out[:, 0] if was_vec else out
        def apply(x):
            arr = np.asarray(x)
            was_vec = arr.ndim == 1
            xh, xl = _to_dd(arr[:, None] if was_vec else arr)
            yh, yl = _apply_dd(xh, xl)
            out = (yh + yl).astype(out_dtype)
            return out[:, 0] if was_vec else out
        sm_h, sm_l = _dd_sqrt(float(m), 0.0)
        invm_h, invm_l = _dd_div(1.0, 0.0, sm_h, sm_l)
        eye_n = np.eye(n)
        Jh = np.vstack([eye_n * invm_h] * m)
        Jl = np.vstack([eye_n * invm_l] * m)
        dJh, dJl = _delta_dd(Jh, Jl)
        Hh, Hl = _dd_matmul(Jh.T, Jl.T, dJh, dJl)
        Hh, Hl = _dd_add(0.5 * Hh, 0.5 * Hl, 0.5 * Hh.T, 0.5 * Hl.T)
        aqh, aql = _dd_matmul(ah, al_m, qh[:, :k], ql[:, :k])
        qtbh, qtbl = _dd_matmul(qh, ql, Tbh, Tbl)
        Fh, Fl = _dd_add(aqh, aql, -qtbh, -qtbl)
        F = Fh + Fl
        q = (qh + ql).astype(out_dtype)
        be = (beh + bel).astype(out_dtype)
        f = float(np.sqrt(np.sum(F * F, axis=0)).max())
        adj_h, adj_l = np.zeros(k), np.zeros(k)
        for i in range(n):
            ph, pl = _dd_mul(qh[i, :-1], ql[i, :-1], qh[i, 1:], ql[i, 1:])
            adj_h, adj_l = _dd_add(adj_h, adj_l, ph, pl)
        b_adj_h, b_adj_l = _dd_mul(beh, bel, adj_h, adj_l)
        p = float(np.max(np.abs(b_adj_h + b_adj_l)))
        mu = float(np.sqrt(4.0 * k * p * p + 2.0 * k * (k - 1) * f * f))
        df = (2.0 / np.sqrt(3.0)) * _dd_frobenius(Eh, El)
        dl = float((4.0 / np.sqrt(3.0)) * k * (f + 2.0 * np.sqrt((4.0 * k * k + 3.0 * k - 1.0) / 3.0) * mu))
        utuh, utul = _dd_matmul(Uph.T, Upl.T, Uph, Upl)
        gh, gl = _dd_add(utuh, utul, -np.eye(m), np.zeros((m, m)))
        gram = _dd_frobenius(gh, gl)
        auh, aul = _apply_dd(Uh, Ul)
        uptbh, uptbl = _dd_matmul(Uph, Upl, Tbh, Tbl)
        rech, recl = _dd_add(auh, aul, -uptbh, -uptbl)
        rec = _dd_frobenius(rech, recl)
        sum_h, sum_l = np.zeros((n, m)), np.zeros((n, m))
        for zh, zl in zip(b_h, b_l):
            sum_h, sum_l = _dd_add(sum_h, sum_l, zh, zl)
        obsh, obsl = _dd_add(sum_h, sum_l, -qh, -ql)
        obs = _dd_frobenius(obsh, obsl)
        ajh, ajl = _apply_dd(Jh, Jl)
        jtajh, jtajl = _dd_matmul(Jh.T, Jl.T, ajh, ajl)
        ambh, ambl = _dd_add(ah, al_m, -Hh, -Hl)
        tot_h, tot_l = _dd_add(jtajh, jtajl, ambh, ambl)
        comp_h, comp_l = _dd_add(0.5 * tot_h, 0.5 * tot_l, -ah, -al_m)
        comp_err = _dd_frobenius(comp_h, comp_l)
        return dict(
            n=n, k=k, q=q,
            Uplus=(Uph + Upl).astype(out_dtype), U=(Uh + Ul).astype(out_dtype),
            E=(Eh + El).astype(out_dtype), G=(Gh + Gl).astype(out_dtype),
            J=(Jh + Jl).astype(out_dtype), H=(Hh + Hl).astype(out_dtype),
            A=(ah + al_m).astype(out_dtype), T=(Th + Tl).astype(out_dtype),
            Tb=(Tbh + Tbl).astype(out_dtype), delta=delta, apply=apply,
            radius_frobenius=float(df), radius_local=float(dl),
            f=f, p_local=p, mu=mu,
            lift_orthogonality=gram, lift_recurrence=rec,
            observation_error=obs, compression_error=comp_err,
        )
    a=np.asarray(A,dtype=out_dtype);v=np.asarray(raw,dtype=out_dtype)
    al=np.asarray(alpha,dtype=out_dtype);be=np.asarray(beta,dtype=out_dtype)
    n,m=v.shape;k=len(al)
    if m!=k+1 or len(be)!=k or np.any(be<=0):raise ValueError('Need a nonterminated k-step run')
    q=v/np.sqrt(np.sum(v*v,axis=0));R=np.triu(q.T@q,1);C=np.eye(m,dtype=out_dtype)
    for j in range(m):
        for i in range(j-1,-1,-1):C[i,j]=-R[i,i+1:j+1]@C[i+1:j+1,j]
    K=np.eye(m,dtype=out_dtype)-C;Z=q@C;blocks=[]
    for r in range(m):blocks.append(Z.copy());Z=Z@K
    Uplus=np.vstack(blocks);U=Uplus[:,:k]
    T=np.diag(al)+np.diag(be[:-1],1)+np.diag(be[:-1],-1)
    Tb=np.vstack([T,be[-1]*np.eye(k,dtype=out_dtype)[-1]])
    E=np.vstack([a@z[:,:k]-z@Tb for z in blocks])
    G=U.T@E;G=(G+G.T)/2
    def delta(x):
        arr = np.asarray(x, dtype=out_dtype)
        was_vec = arr.ndim == 1
        xx = arr[:, None] if was_vec else arr
        out = -E@(U.T@xx)-U@(E.T@xx)+U@(G@(U.T@xx))
        return out[:, 0] if was_vec else out
    def apply(x):
        arr = np.asarray(x, dtype=out_dtype)
        was_vec = arr.ndim == 1
        xx2 = arr[:, None] if was_vec else arr
        xx = xx2.reshape(m, n, -1)
        out = np.vstack([a@y for y in xx]) + delta(xx2)
        return out[:, 0] if was_vec else out
    J=np.vstack([np.eye(n,dtype=out_dtype)]*m)/np.sqrt(out_dtype.type(m))
    H=J.T@delta(J);H=(H+H.T)/2
    F=a@q[:,:k]-q@Tb;M=(Tb@R[:k,:k]-R@Tb)[:k]
    f=np.sqrt(np.sum(F*F,axis=0)).max()
    p=np.max(abs(be*np.sum(q[:,:-1]*q[:,1:],axis=0)))
    mu=np.sqrt(4*k*p*p+2*k*(k-1)*f*f)
    s3=np.sqrt(out_dtype.type(3))
    df=(2/s3)*np.sqrt(np.sum(E*E))
    dl=(4/s3)*out_dtype.type(k)*(f+2*np.sqrt(out_dtype.type(4*k*k+3*k-1)/out_dtype.type(3))*mu)
    # Low-rank residual diagnostics; no Nm-square matrices.
    gram=np.sqrt(np.sum((Uplus.T@Uplus-np.eye(m))**2))
    rec=np.sqrt(np.sum((apply(U)-Uplus@Tb)**2))
    obs=np.sqrt(np.sum((projection(Uplus,n,m)-q)**2))
    compression=(J.T@(apply(J))+a-H)/2-a
    data=dict(n=n,k=k,q=q,Uplus=Uplus,U=U,E=E,G=G,J=J,H=H,A=a,T=T,Tb=Tb,
              delta=delta,apply=apply,radius_frobenius=float(df),radius_local=float(dl),
              f=float(f),p_local=float(p),mu=float(mu),
              lift_orthogonality=float(gram),lift_recurrence=float(rec),observation_error=float(obs),
              compression_error=float(np.sqrt(np.sum(compression**2))))
    return data


def _recorded_inputs(A, raw, alpha, beta):
    rows=_extract_2d(A)
    vr=([[raw[i,j] for j in range(raw.cols)] for i in range(raw.rows)]
        if _is_mp_matrix(raw) else [list(row) for row in raw])
    al=list(alpha);be=list(beta);k=len(al);n=len(rows)
    if k<1 or len(be)!=k or len(vr)!=n or any(len(row)!=k+1 for row in vr):
        raise ValueError('Expected A n x n, raw n x (k+1), and k coefficients')
    for i,row in enumerate(rows):
        for j,x in enumerate(row):
            if _exact_rat(x)!=_exact_rat(rows[j][i]):
                raise ValueError('A must be exactly symmetric')
    for row in vr:
        for x in row:_exact_rat(x)
    for x in al:_exact_rat(x)
    if any(_exact_rat(x)<=0 for x in be):
        raise ValueError('A nonterminated run requires positive beta values')
    if any(not any(_exact_rat(vr[i][j]) for i in range(n)) for j in range(k+1)):
        raise ValueError('Recorded columns must be nonzero')
    return rows,vr,al,be


def _reduced_grams(ctx, a, v, al, be):
    """Shared private-context algebra; works with mp and outward intervals."""
    n,m=v.rows,v.cols;k=m-1;q=ctx.matrix(n,m)
    for j in range(m):
        length=ctx.sqrt(sum(v[i,j]**2 for i in range(n)))
        for i in range(n):q[i,j]=v[i,j]/length
    R=ctx.matrix(m,m)
    for i in range(m):
        for j in range(i+1,m):R[i,j]=sum(q[t,i]*q[t,j] for t in range(n))
    C=ctx.eye(m)
    for j in range(m):
        for i in range(j-1,-1,-1):C[i,j]=-sum(R[i,t]*C[t,j] for t in range(i+1,j+1))
    K=ctx.eye(m)-C;Tb=ctx.matrix(m,k)
    for j in range(k):
        Tb[j,j]=al[j];Tb[j+1,j]=be[j]
        if j:Tb[j-1,j]=be[j-1]
    qk=q[:,:k];F=a*qk-q*Tb;Rk=R[:k,:k];Ck=C[:k,:k];Kk=K[:k,:k]
    M=(Tb*Rk-R*Tb)[:k,:];Lc=Ck*M*Ck
    FtF=F.T*F;FtQ=F.T*qk;QtQ=ctx.eye(k)+Rk+Rk.T
    EtE=ctx.matrix(k,k);G=ctx.matrix(k,k);Dr=ctx.matrix(k,k);power=ctx.eye(k)
    for _ in range(m):
        next_D=Dr*Kk+power*Lc;X=Ck*power;Y=Dr-next_D
        EtE+=X.T*FtF*X+X.T*FtQ*Y+Y.T*FtQ.T*X+Y.T*QtQ*Y
        G+=X.T*(FtQ.T*X+QtQ*Y)
        Dr=next_D;power=power*Kk
    return EtE,G


def reduced_perturbation_norms(A, raw, alpha, beta, dps=80):
    """High-precision numerical reduction, NOT an outward certificate.

    Returns diagnostic_* keys, raw positivity/skew defects, and any explicitly
    reported tiny PSD roundoff adjustment. Input conversion never uses float.
    The matrix-vector products and initial inner products still depend on N.
    """
    rows,vr,als,bes=_recorded_inputs(A,raw,alpha,beta)
    ctx=mp.mp.clone();ctx.dps=_positive_integer(dps,'dps',30)
    a=_matrix(ctx,rows);v=_matrix_rect(ctx,vr)
    al=[_to_mpf(ctx,x) for x in als];be=[_to_mpf(ctx,x) for x in bes]
    EtE,G=_reduced_grams(ctx,a,v,al,be)
    skewE=ctx.norm(EtE-EtE.T);skewG=ctx.norm(G-G.T)
    EtE=(EtE+EtE.T)/2;G=(G+G.T)/2
    ev=ctx.eigsy(EtE,eigvals_only=True)
    perp=EtE-G*G;pv,P=ctx.eigsy((perp+perp.T)/2)
    scale=max([abs(x) for x in ev]+[ctx.mpf(0)])
    arithmetic_scale=max(scale,ctx.norm(a)**2,max(abs(x) for x in al+be)**2)
    tol=ctx.power(10,-ctx.dps+10)*arithmetic_scale
    if min(ev)<-tol or min(pv)<-tol:
        raise ArithmeticError('Unresolved PSD defect: increase dps')
    adjustment=max(ctx.mpf(0),-min(ev),-min(pv))
    Rp=P*ctx.diag([ctx.sqrt(max(ctx.mpf(0),x)) for x in pv])*P.T
    k=G.rows;small=ctx.matrix(2*k,2*k)
    for i in range(k):
        for j in range(k):
            small[i,j]=-G[i,j];small[i,k+j]=small[k+j,i]=-Rp[i,j]
    traceE=sum(EtE[i,i] for i in range(k))
    normE=ctx.sqrt(max(ctx.mpf(0),max(ev)));normF=ctx.sqrt(max(ctx.mpf(0),traceE))
    normD=max(abs(x) for x in ctx.eigsy(small,eigvals_only=True))
    sigma=max(abs(x) for x in ctx.eigsy(G,eigvals_only=True));rho=ctx.sqrt(max(ctx.mpf(0),max(pv)))
    return dict(dps=ctx.dps, diagnostic_norm_E_frobenius=float(normF),
        diagnostic_norm_E_2=float(normE),diagnostic_norm_Delta_zero_block_2=float(normD),
        diagnostic_norm_Delta_optimal_2=float(normE),
        diagnostic_zero_block_sigma_rho=float((sigma+ctx.sqrt(sigma*sigma+4*rho*rho))/2),
        diagnostic_zero_block_2_over_sqrt3_E_2=float(2/ctx.sqrt(3)*normE),
        diagnostic_zero_block_2_over_sqrt3_E_F=float(2/ctx.sqrt(3)*normF),
        diagnostic_min_ETE_eigenvalue=ctx.nstr(min(ev),25),
        diagnostic_min_perp_eigenvalue=ctx.nstr(min(pv),25),
        diagnostic_trace_ETE=ctx.nstr(traceE,25),diagnostic_ETE_skew=ctx.nstr(skewE,25),diagnostic_G_skew=ctx.nstr(skewG,25),
        diagnostic_psd_roundoff_adjustment=ctx.nstr(adjustment,25))


def _interval_endpoint(x,which):
    sign,man,exp,_=x._mpi_[which]
    return Fraction((-1 if sign else 1)*int(man))*Fraction(2)**int(exp)


def _interval_record(value,dps,method,correction):
    lo=_interval_endpoint(value,0);hi=_interval_endpoint(value,1)
    if hi==0:upper=Fraction(0)
    else:
        ctx=mp.mp.clone();ctx.dps=max(80,dps)
        xx=ctx.mpf(hi.numerator)/hi.denominator
        step=Fraction(10)**(int(ctx.floor(ctx.log10(xx)))-11)
        upper=((hi//step)+1)*step
    return dict(enclosure=str(value),lower_fraction=str(lo),upper_fraction=str(hi),
        certified_radius_fraction=str(upper),certified_radius=float(upper),dps=dps,
        method=method,correction=correction,
        exact_input_import=True,float_radius_is_display_only=True)


def reduced_interval_radius(A, raw, alpha, beta, dps=60, correction='optimal'):
    """Outward trace(E^T E) certificate in k-dimensional coordinates.

    Initial products depend on N. The final radius certifies a norm-preserving
    correction when correction='optimal', and the old zero block otherwise.
    All finite mpf, longdouble, integer, Fraction and binary64 inputs are
    imported exactly into a private interval context before enclosure.
    """
    rows,vr,als,bes=_recorded_inputs(A,raw,alpha,beta)
    if correction not in ('optimal','zero_block'):raise ValueError('Unknown correction')
    iv=mp.ctx_iv.MPIntervalContext();iv.dps=_positive_integer(dps,'dps',30)
    def cv(x):
        f=_exact_rat(x);return iv.mpf(f.numerator)/f.denominator
    a=iv.matrix([[cv(x) for x in row] for row in rows]);v=iv.matrix([[cv(x) for x in row] for row in vr])
    ETE,_=_reduced_grams(iv,a,v,[cv(x) for x in als],[cv(x) for x in bes])
    square=sum(ETE[i,i] for i in range(len(als)))
    lo=_interval_endpoint(square,0);hi=_interval_endpoint(square,1)
    if hi<0:raise ArithmeticError('Invalid interval trace')
    # The exact trace is nonnegative by the proved Gram identity. Intersecting
    # its enclosure with [0,infinity) is rigorous, unlike numerical PSD clipping.
    if lo<0:square=iv.mpf([0,square.b])
    val=iv.sqrt(square)
    if correction=='zero_block':val*=2/iv.sqrt(3)
    result=_interval_record(val,iv.dps,'reduced_Gram_trace',correction)
    result['nonnegative_trace_intersection_used']=bool(lo<0)
    return result


def dense_balanced_model(model):
    """Materialize only for modest N,k; spectrum and spectral-projector tests."""
    a=model['A'];n=len(a);m=model['k']+1;d=n*m
    B=np.asarray(model['apply'](np.eye(d,dtype=a.dtype)),dtype=float);B=(B+B.T)/2
    Bb=np.zeros((d+n,d+n));Bb[:d,:d]=B;Bb[d:,d:]=a-model['H']
    Jb=np.vstack([model['J'],np.eye(n)])/np.sqrt(2)
    return Bb,np.asarray(Jb,dtype=float)


def problem(n, family='diagonal', exponent=0):
    """Exactly representable simple spectrum, two separated upper eigenvalues.

    Base eigenvalues 1,...,n-2,2n,4n divided by 4n. n is a power of two.
    Dense form H diag(lambda) H^T/n uses the integer Sylvester Hadamard H;
    entries are dyadic, so no accidental loss of symmetry or eigenvalue drift.
    """
    if n<4 or n&(n-1):raise ValueError('n must be a power of two >=4')
    lam=np.r_[np.arange(1,n-1),2*n,4*n].astype(float)/(4*n)
    if family=='diagonal':A=np.diag(lam);V=np.eye(n)
    elif family=='hadamard':
        H=hadamard(n).astype(float);A=((H*lam)@H.T)/n;V=H/np.sqrt(n)
    else:raise ValueError('Unknown family')
    rng=np.random.default_rng(20261116+n);start=rng.integers(1,10,size=n).astype(float)
    return np.ldexp(A,exponent),start,np.ldexp(lam,exponent),V


def ritz_diagnostics(A,raw,alpha,beta,eigenvalues,eigenvectors):
    """Actual residual/gap and duplicate-direction diagnostics in binary64."""
    a=np.asarray(A,dtype=float);raw=np.asarray(raw,dtype=float);k=len(alpha)
    eigenvalues=np.asarray(eigenvalues,dtype=float).reshape(-1)
    eigenvectors=np.asarray(eigenvectors,dtype=float)
    scale=max(abs(eigenvalues));theta,Y=eigh_tridiagonal(np.asarray(alpha)/scale,np.asarray(beta[:-1])/scale,lapack_driver='stev')
    theta*=scale;X=raw[:,:k]@Y;norms=np.linalg.norm(X,axis=0)
    nonzero=norms>0;safe_norms=np.where(nonzero,norms,1.0);Z=X/safe_norms
    residuals=np.where(nonzero,np.linalg.norm(a@Z-Z*theta,axis=0)/scale,np.inf)
    nearest=np.argmin(abs(theta[:,None]-eigenvalues),axis=1)
    distance=abs(theta-eigenvalues[nearest])/scale
    if len(eigenvalues)==1:
        gaps=np.full(k,np.inf)
        eta=np.where(nonzero,0.0,1.0)
    else:
        gaps=np.array([np.min(abs(theta[j]-np.delete(eigenvalues,nearest[j]))) for j in range(k)])/scale
        eta=np.ones(k)
        mask=(gaps>0)&nonzero
        eta[mask]=np.minimum(1.0,residuals[mask]/gaps[mask])
    sine=np.where(nonzero,np.linalg.norm(Z-eigenvectors[:,nearest]*np.sum(eigenvectors[:,nearest]*Z,axis=0),axis=0),1.0)
    accepted=nonzero&(residuals<=1e-4)&(distance<=1e-4)
    extra=sum(max(0,int(np.sum(accepted&(nearest==i)))-1) for i in range(len(a)))
    overlaps=[];lower=[]
    for i in range(k):
        for j in range(i+1,k):
            if accepted[i] and accepted[j] and nearest[i]==nearest[j]:
                overlaps.append(abs(float(Z[:,i]@Z[:,j])))
                lower.append(max(0,np.sqrt(max(0,1-eta[i]**2))*np.sqrt(max(0,1-eta[j]**2))-eta[i]*eta[j]))
    return dict(theta=theta, Y=Y, Z=Z, residuals=residuals, distance=distance, accepted=accepted,
                nearest=nearest, eta=eta, sine=sine,
                ghosts=extra, pairs=len(overlaps), minimum_overlap=min(overlaps,default=None),
                minimum_overlap_bound=min(lower,default=None),
                angle_bound_violation=float(np.max(sine-eta)),
                pair_bound_excess=max([b-o for b,o in zip(lower,overlaps)],default=0.))


def interval_radius(A,raw,alpha,beta,dps=50,correction='optimal'):
    """Full outward Frobenius certificate, exact input import, private context.

    Default: ||E||_F for a norm-preserving correction. Set zero_block for
    (2/sqrt(3))||E||_F and the original GA correction. The returned rational
    certificate is authoritative; the binary64 field is a display value.
    """
    rows,vr,als,bes=_recorded_inputs(A,raw,alpha,beta)
    if correction not in ('optimal','zero_block'):raise ValueError('Unknown correction')
    iv=mp.ctx_iv.MPIntervalContext();iv.dps=_positive_integer(dps,'dps',30)
    def cv(x):
        q=_exact_rat(x);return iv.mpf(q.numerator)/q.denominator
    n=len(rows);m=len(als)+1;k=m-1
    a=iv.matrix([[cv(x) for x in row] for row in rows]);al=[cv(x) for x in als];be=[cv(x) for x in bes]
    q=iv.matrix(n,m)
    for j in range(m):
        col=[cv(vr[i][j]) for i in range(n)];length=iv.sqrt(sum(x*x for x in col))
        for i in range(n):q[i,j]=col[i]/length
    R=iv.matrix(m,m)
    for i in range(m):
        for j in range(i+1,m):R[i,j]=sum(q[t,i]*q[t,j] for t in range(n))
    C=iv.eye(m)
    for j in range(m):
        for i in range(j-1,-1,-1):C[i,j]=-sum(R[i,t]*C[t,j] for t in range(i+1,j+1))
    K=iv.eye(m)-C;Z=q*C;square=iv.mpf(0)
    for _ in range(m):
        AZ=a*Z
        for i in range(n):
            for j in range(k):
                e=AZ[i,j]-al[j]*Z[i,j]-be[j]*Z[i,j+1]
                if j:e-=be[j-1]*Z[i,j-1]
                square+=e**2
        Z=Z*K
    val=iv.sqrt(square)
    if correction=='zero_block':val*=2/iv.sqrt(3)
    return _interval_record(val,iv.dps,'full_lift_Frobenius',correction)


def _exact_rat(x):
    if isinstance(x,(bool,complex,np.complexfloating)) or hasattr(x,'_mpc_'):
        raise TypeError('Finite real numeric input required')
    if isinstance(x,Fraction):return x
    if isinstance(x,(int,np.integer)):return Fraction(int(x))
    if isinstance(x,str):return Fraction(x)
    if hasattr(x,'_mpf_'):
        sign,man,exp,_=x._mpf_
        if man==0 and exp!=0:raise ValueError('Finite input required')
        return Fraction((-1 if sign else 1)*int(man))*Fraction(2)**int(exp)
    if isinstance(x,(float,np.floating)) and np.isfinite(x):
        num,den=x.as_integer_ratio();return Fraction(int(num),int(den))
    raise TypeError('Unsupported or nonfinite scalar; use an exact rational input')


def exact_polynomial_obstruction(raw,alpha,beta,eigenvalue,coordinate,scale,radius):
    """Single-band Chebyshev and monomial exact-rational projection lower bound.

    Returns conservative log10 lower bounds verified by rational comparison.
    Pass radius as a Fraction, int, or decimal str so binary float rounding
    cannot under-represent a non-dyadic radius. The optional usable
    scaled-orthogonal map has c <= 1/kappa.
    """
    if isinstance(radius, (bool, float, np.floating)):
        raise TypeError('Pass radius as Fraction, int, or decimal str to preserve strict rational bounds')
    k=len(alpha);m=k+1
    if k < 1 or len(beta) != k: raise ValueError('Consistent positive Lanczos step count required')
    a=_exact_rat(scale);r=Fraction(radius)
    if a <= 0 or r <= 0: raise ValueError('Positive scale and radius required')
    raw_rows = [[raw[i, j] for j in range(raw.cols)] for i in range(raw.rows)] if _is_mp_matrix(raw) else [list(row) for row in raw]
    if coordinate < 0 or coordinate >= len(raw_rows) or len(raw_rows[coordinate]) != m:
        raise ValueError('Invalid coordinate or raw column count')
    al=[_exact_rat(x) for x in alpha]+[Fraction(0)]
    be=[_exact_rat(x) for x in beta];lam=_exact_rat(eigenvalue)
    if any(x<=0 for x in be):raise ValueError('Positive beta required')
    row=[_exact_rat(x) for x in raw_rows[coordinate]]
    def step_r(vec):
        return [((al[j]-lam)*vec[j]+(be[j-1]*vec[j-1] if j else 0)+(be[j]*vec[j+1] if j+1<m else 0))/r for j in range(m)]
    # Monomial powers ((t - lam)/r)^d = ((t - lam)/a)^d * (a/r)^d
    vm=[Fraction(1)]+[Fraction(0)]*k
    best_mono=Fraction(0);mono_deg=0
    for d in range(1,k+1):
        vm=step_r(vm)
        kap_m=abs(sum(x*y for x,y in zip(row,vm)))
        if kap_m>best_mono:best_mono=kap_m;mono_deg=d
    # Chebyshev T_d((t - lam)/r) for 0 <= d <= k
    u0=[Fraction(1)]+[Fraction(0)]*k
    u1=step_r(u0)
    best=abs(sum(x*y for x,y in zip(row,u0)));degree=0
    t1=abs(sum(x*y for x,y in zip(row,u1)))
    if t1>best:best=t1;degree=1
    for d in range(2,k+1):
        zu1=step_r(u1)
        u2=[2*zu1[j]-u0[j] for j in range(m)]
        td=abs(sum(x*y for x,y in zip(row,u2)))
        if td>best:best=td;degree=d
        u0,u1=u1,u2
    def _log10_strict(val):
        if not val: return None
        e=len(str(val.numerator))-len(str(val.denominator))
        while Fraction(10)**e>=val:e-=1
        while Fraction(10)**(e+1)<val:e+=1
        return e
    e=_log10_strict(best)
    if e is None:return dict(log10_lower=None,degree=0,monomial_log10_lower=None,monomial_degree=0)
    em=_log10_strict(best_mono)
    return dict(log10_lower=e,degree=degree,strict_lower='10^'+str(e),
                monomial_log10_lower=em,monomial_degree=mono_deg)


def exact_multiband_obstruction(raw,alpha,beta,eigenvalues,radius,family='diagonal'):
    """Multi-band l2-summed Chebyshev exact-rational bound for diagonal or Hadamard A."""
    if isinstance(radius, (bool, float, np.floating)):
        raise TypeError('Pass radius as Fraction, int, or decimal str to preserve strict rational bounds')
    k=len(alpha);m=k+1
    if k < 1 or len(beta) != k: raise ValueError('Consistent positive Lanczos step count required')
    r=Fraction(radius)
    if r <= 0: raise ValueError('Positive radius required')
    raw_rows = [[_exact_rat(raw[i, j]) for j in range(raw.cols)] for i in range(raw.rows)] if _is_mp_matrix(raw) else [[_exact_rat(x) for x in row] for row in raw]
    n=len(raw_rows)
    if n<1 or any(len(row)!=m for row in raw_rows):raise ValueError('Invalid raw column count')
    lams=[_exact_rat(x) for x in eigenvalues]
    if len(lams) != n: raise ValueError('Eigenvalue count must match matrix dimension')
    if any(abs(lams[i]-lams[j])<=2*r for i in range(n) for j in range(i)):
        raise ValueError('Multi-band certificate requires pairwise disjoint bands')
    if family == 'diagonal':
        unnorm_vecs = [[Fraction(1 if j == i else 0) for j in range(n)] for i in range(n)]
        norm_sq_div = Fraction(1)
    elif family == 'hadamard':
        H = hadamard(n)
        unnorm_vecs = [[Fraction(int(H[j, i])) for j in range(n)] for i in range(n)]
        norm_sq_div = Fraction(n)
    else:
        raise ValueError('Exact multiband obstruction supports diagonal or hadamard family')
    al=[_exact_rat(x) for x in alpha]+[Fraction(0)]
    be=[_exact_rat(x) for x in beta]
    if any(x<=0 for x in be):raise ValueError('Positive beta required')
    total_sq=Fraction(0)
    best_deg=0
    best_band_sq=Fraction(0)
    for i in range(n):
        lam=lams[i]
        vi=unnorm_vecs[i]
        proj_row=[sum(vi[row_idx]*raw_rows[row_idx][col_idx] for row_idx in range(n)) for col_idx in range(m)]
        def step_r(vec):
            return [((al[j]-lam)*vec[j]+(be[j-1]*vec[j-1] if j else 0)+(be[j]*vec[j+1] if j+1<m else 0))/r for j in range(m)]
        u0=[Fraction(1)]+[Fraction(0)]*k
        u1=step_r(u0)
        b_best=abs(sum(x*y for x,y in zip(proj_row,u0)));b_deg=0
        t1=abs(sum(x*y for x,y in zip(proj_row,u1)))
        if t1>b_best:b_best=t1;b_deg=1
        for d in range(2,k+1):
            zu1=step_r(u1)
            u2=[2*zu1[j]-u0[j] for j in range(m)]
            td=abs(sum(x*y for x,y in zip(proj_row,u2)))
            if td>b_best:b_best=td;b_deg=d
            u0,u1=u1,u2
        band_sq=(b_best*b_best)/norm_sq_div
        total_sq+=band_sq
        if band_sq>best_band_sq:best_band_sq=band_sq;best_deg=b_deg
    if not total_sq:return dict(log10_lower=None,degree=0)
    e=(len(str(total_sq.numerator))-len(str(total_sq.denominator)))//2
    while Fraction(10)**(2*e)>=total_sq:e-=1
    while Fraction(10)**(2*(e+1))<total_sq:e+=1
    return dict(log10_lower=e,degree=best_deg,strict_lower='10^'+str(e))


def high_precision_model(A,raw,alpha,beta,dps=100,correction='optimal'):
    """Private-context finite operator; optimal or original zero-block correction.

    Optimal uses d=(1+sqrt(eps))*||E||_2 in the norm-preserving formula to
    avoid a singular boundary inverse. It is a high-precision DIAGNOSTIC
    approximation to the norm-optimal operator, not an outward certificate.
    """
    _recorded_inputs(A,raw,alpha,beta)
    if correction not in ('optimal','zero_block'):raise ValueError('Unknown correction')
    ctx=mp.mp.clone();ctx.dps=_positive_integer(dps,'dps',30);a=_matrix(ctx,A);v=_matrix_rect(ctx,raw)
    n,m=v.rows,v.cols;k=m-1;q=ctx.matrix(n,m)
    for j in range(m):
        norm=ctx.sqrt(sum(v[i,j]**2 for i in range(n)))
        for i in range(n):q[i,j]=v[i,j]/norm
    R=ctx.matrix(m,m)
    for i in range(m):
        for j in range(i+1,m):R[i,j]=sum(q[t,i]*q[t,j] for t in range(n))
    C=ctx.eye(m)
    for j in range(m):
        for i in range(j-1,-1,-1):C[i,j]=-sum(R[i,t]*C[t,j] for t in range(i+1,j+1))
    K=ctx.eye(m)-C;z=q*C;Up=ctx.matrix(n*m,m)
    for r in range(m):
        for i in range(n):
            for j in range(m):Up[r*n+i,j]=z[i,j]
        z=z*K
    U=Up[:,:k];al=[_to_mpf(ctx,x) for x in alpha];be=[_to_mpf(ctx,x) for x in beta]
    Tb=ctx.matrix(m,k)
    for j in range(k):
        Tb[j,j]=al[j];Tb[j+1,j]=be[j]
        if j:Tb[j-1,j]=be[j-1]
    def base(x):
        y=ctx.matrix(x.rows,x.cols)
        for r in range(m):
            block=a*x[r*n:(r+1)*n,:]
            for i in range(n):
                for j in range(x.cols):y[r*n+i,j]=block[i,j]
        return y
    E=base(U)-Up*Tb;G=U.T*E;G=(G+G.T)/2
    EtE=E.T*E;EtE=(EtE+EtE.T)/2
    normE=ctx.sqrt(max([ctx.mpf(0)]+list(ctx.eigsy(EtE,eigvals_only=True))))
    padding=ctx.sqrt(ctx.eps);d=normE*(1+padding)
    Eperp=E-U*G;gain=ctx.matrix(k,k)
    if correction=='optimal' and normE:
        gain=G*((d*d*ctx.eye(k)-G*G)**-1)
        gain=(gain+gain.T)/2
    def operation(x):
        xx=ctx.matrix(x);y=base(xx)-E*(U.T*xx)-U*(E.T*xx)+U*(G*(U.T*xx))
        if correction=='optimal':y+=Eperp*(gain*(Eperp.T*xx))
        return y
    return dict(ctx=ctx,A=a,q=q,Uplus=Up,E=E,alpha=al,beta=be,apply=operation,
                correction=correction,diagnostic_norm_E_2=ctx.nstr(normE,30),
                diagnostic_relative_padding=ctx.nstr(padding,15),
                diagnostic_delta_bound=ctx.nstr(d if correction=='optimal' else 2/ctx.sqrt(3)*normE,30))


def lifted_reference(A,raw,alpha,beta,dps=100,correction='optimal'):
    """Independent fully reorthogonalized run on the selected finite model."""
    model=high_precision_model(A,raw,alpha,beta,dps,correction)
    ctx=model['ctx'];a=model['A'];q=model['q'];Up=model['Uplus']
    al=model['alpha'];be=model['beta'];n,m=q.rows,q.cols;k=m-1
    def operation(c,x):
        y=model['apply'](x)
        return [c.mpf(y[i]) for i in range(y.rows)]
    start=[Up[i,0] for i in range(Up.rows)]
    ref=lanczos_exact(None,start,steps=k,dps=dps,matvec=operation,dimension=n*m)
    aq=max(abs(ref.alpha[j]-al[j]) for j in range(k));bq=max(abs(ref.beta[j]-be[j]) for j in range(k))
    uq=ctx.sqrt(sum((ref.Q[i,j]-Up[i,j])**2 for i in range(n*m) for j in range(m)))
    pq=ctx.sqrt(sum((sum(ref.Q[r*n+i,j] for r in range(m))-q[i,j])**2 for i in range(n) for j in range(m)))
    scale=max(sum(abs(a[i,j]) for j in range(n)) for i in range(n))
    return dict(dps=dps,correction=correction,
                diagnostic_norm_E_2=model['diagnostic_norm_E_2'],
                diagnostic_delta_bound=model['diagnostic_delta_bound'],
                diagnostic_relative_padding=model['diagnostic_relative_padding'],
                alpha_error_relative=ctx.nstr(aq/scale,25),beta_error_relative=ctx.nstr(bq/scale,25),
                lifted_vector_error=ctx.nstr(uq,25),projection_error=ctx.nstr(pq,25),
                orthogonality=ref.orthogonality,recurrence_residual=ref.recurrence_residual)
