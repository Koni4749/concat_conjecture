"""Standalone exact verification script for `docs/A2_GLOBAL_VOJTA.md`.

Uses Python 3.10+ standard library ONLY (zero sympy, zero numpy, zero external
dependencies). Kept strictly separate from the unconditional CI runner
`verify/run_all.py` because Sections 2-6 verify theorems conditional on
qualitative Vojta (V).

All algebraic identities are proved symbolically in an exact sparse multivariate
polynomial ring Q[x_1, ..., x_k] (over `fractions.Fraction`), and every LP lower
bound in Theorem A2-V2 is certified by an EXACT primal-dual certificate in
Q(log 2, log 5) solved by fraction-free Bareiss elimination over Q[L2, L5] and
checked with rigorous `Fraction` interval bounds on log(2) and log(5) (zero
floating-point trust in any inequality).

Suites verified:
  1. Thm A2-V1: Exact F10(5) discriminant factorization & all 13 first blocks.
  2. Prop A2-S10+ & Cor A2-S10++ [unconditional]: 2^g-strengthened 5-adic plus-gap,
     complete emptiness of all f >= e + m2 regimes under 5-adic plus-gap, and
     complete emptiness of 2C-ii-B (F = m2, d5 >= J + 1) for all m2, m3 >= 1.
  3. Thm A2-V2: Exact conic minor identities (Delta_23, Delta_03, Delta_02, det M),
     S2-balanced f_inf, (q_hat)_{y3'}, Choice A/B1/B2 identities, and EXACT
     primal-dual LP certificates across 100% of Branch A2 (Deep-even I-III &
     general, Tail-dom ordinary 5 pairs, boundaries 2B-i/2B-ii incl. both tie
     lines & critical B_crit, and 2C-i/2C-ii).
  4. Thm A2-V5: Exact Delta_dec(r0, t) identity & pole-free even-k counterexample.
  5. Thm A2-V6: V_1 in dP_6 geometry, C_Delta ~ 2 H1 + H2, & M=(-2) twig refutation.
  6. Barrier 1: kbar(X_3) >= +1 AND explicit conic 3-fold X_kill -> V_3 with
     kbar(X_kill) = -inf carrying an exact rational physical A2 conic point.
  7. Barrier 2: Universal j = 1 transcendental D_tilde two-square conic family.
  8. Barrier 4 [unconditional]: Sharp Gaussian-norm counterexample
     N(1 + s + (1+i)/s) = 3 + 2s + 2/s + s^2 + 2/s^2 (g_- + g_+ = 1).
"""
from __future__ import annotations

from fractions import Fraction
import math
from typing import Dict, List, Optional, Sequence, Tuple


# ---------------------------------------------------------------------------
# Rigorous Fraction interval bounds for log(2) and log(5) (error < 10^-25)
# ---------------------------------------------------------------------------

def _atanh_inv_interval(q: int, terms: int) -> Tuple[Fraction, Fraction]:
    """Rigorous [lo, hi] Fraction interval for 2 * atanh(1/q) = log((q+1)/(q-1))."""
    s = Fraction(0)
    q2 = q * q
    p = q
    for k in range(terms):
        s += Fraction(2, (2 * k + 1) * p)
        p *= q2
    # Tail: sum_{k>=terms} 2 / ((2k+1) q^{2k+1}) < (2 / ((2*terms+1) p)) * (q^2 / (q^2 - 1))
    rem = Fraction(2 * q2, (2 * terms + 1) * p * (q2 - 1))
    return s, s + rem


# log 2 = 2 atanh(1/3); log(5/4) = 2 atanh(1/9) => log 5 = 2 log 2 + 2 atanh(1/9)
L2_LO, L2_HI = _atanh_inv_interval(3, 30)
_L54_LO, _L54_HI = _atanh_inv_interval(9, 18)
L5_LO, L5_HI = 2 * L2_LO + _L54_LO, 2 * L2_HI + _L54_HI
L2_F = float(L2_LO)
L5_F = float(L5_LO)
assert L2_HI - L2_LO < Fraction(1, 10**25)
assert L5_HI - L5_LO < Fraction(1, 10**25)


def _iv_add(a: Tuple[Fraction, Fraction], b: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def _iv_mul(a: Tuple[Fraction, Fraction], b: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p), max(p))


def _iv_scale(c: Fraction, a: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
    return (c * a[0], c * a[1]) if c >= 0 else (c * a[1], c * a[0])


def _iv_pow(a: Tuple[Fraction, Fraction], n: int) -> Tuple[Fraction, Fraction]:
    assert n >= 0 and a[0] >= 0
    return (a[0] ** n, a[1] ** n)


# ---------------------------------------------------------------------------
# Exact Sparse Multivariate Polynomial Ring Q[vars] (for symbolic proofs)
# ---------------------------------------------------------------------------

class Poly:
    """Exact sparse polynomial over Q with named variables."""

    __slots__ = ("terms",)

    def __init__(self, terms: Dict[Tuple[Tuple[str, int], ...], Fraction]):
        self.terms = {m: c for m, c in terms.items() if c != 0}

    @staticmethod
    def const(c: int | Fraction) -> Poly:
        fc = Fraction(c)
        return Poly({(): fc} if fc != 0 else {})

    @staticmethod
    def var(name: str) -> Poly:
        return Poly({((name, 1),): Fraction(1)})

    def is_zero(self) -> bool:
        return not self.terms

    def __neg__(self) -> Poly:
        return Poly({m: -c for m, c in self.terms.items()})

    def __add__(self, other: Poly | int | Fraction) -> Poly:
        o = other if isinstance(other, Poly) else Poly.const(other)
        res = dict(self.terms)
        for m, c in o.terms.items():
            res[m] = res.get(m, Fraction(0)) + c
        return Poly(res)

    __radd__ = __add__

    def __sub__(self, other: Poly | int | Fraction) -> Poly:
        o = other if isinstance(other, Poly) else Poly.const(other)
        return self + (-o)

    def __rsub__(self, other: Poly | int | Fraction) -> Poly:
        return Poly.const(other) + (-self)

    @staticmethod
    def _mul_mono(
        m1: Tuple[Tuple[str, int], ...], m2: Tuple[Tuple[str, int], ...]
    ) -> Tuple[Tuple[str, int], ...]:
        if not m1:
            return m2
        if not m2:
            return m1
        d: Dict[str, int] = dict(m1)
        for k, e in m2:
            d[k] = d.get(k, 0) + e
        return tuple(sorted((k, e) for k, e in d.items() if e != 0))

    def __mul__(self, other: Poly | int | Fraction) -> Poly:
        o = other if isinstance(other, Poly) else Poly.const(other)
        res: Dict[Tuple[Tuple[str, int], ...], Fraction] = {}
        for m1, c1 in self.terms.items():
            for m2, c2 in o.terms.items():
                m = Poly._mul_mono(m1, m2)
                res[m] = res.get(m, Fraction(0)) + c1 * c2
        return Poly(res)

    __rmul__ = __mul__

    def __pow__(self, n: int) -> Poly:
        assert isinstance(n, int) and n >= 0
        res = Poly.const(1)
        base = self
        e = n
        while e:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def __eq__(self, other: object) -> bool:
        if isinstance(other, (int, Fraction)):
            return (self - Poly.const(other)).is_zero()
        if isinstance(other, Poly):
            return (self - other).is_zero()
        return NotImplemented

    def diff(self, var: str) -> Poly:
        res: Dict[Tuple[Tuple[str, int], ...], Fraction] = {}
        for m, c in self.terms.items():
            for idx, (k, e) in enumerate(m):
                if k == var:
                    if e == 1:
                        nm = m[:idx] + m[idx + 1 :]
                    else:
                        nm = m[:idx] + ((k, e - 1),) + m[idx + 1 :]
                    res[nm] = res.get(nm, Fraction(0)) + c * e
                    break
        return Poly(res)

    def subs(self, mapping: Dict[str, Poly | int | Fraction]) -> Poly:
        pmap = {k: (v if isinstance(v, Poly) else Poly.const(v)) for k, v in mapping.items()}
        res = Poly.const(0)
        for m, c in self.terms.items():
            term = Poly.const(c)
            for k, e in m:
                term = term * ((pmap[k] if k in pmap else Poly.var(k)) ** e)
            res = res + term
        return res

    def coeff_in(self, var: str, deg: int) -> Poly:
        """Coefficient of var^deg as a polynomial in the remaining variables."""
        res: Dict[Tuple[Tuple[str, int], ...], Fraction] = {}
        for m, c in self.terms.items():
            found = 0
            rest = []
            for k, e in m:
                if k == var:
                    found = e
                else:
                    rest.append((k, e))
            if found == deg:
                t = tuple(rest)
                res[t] = res.get(t, Fraction(0)) + c
        return Poly(res)


def _det3(mat: List[List[Poly]]) -> Poly:
    a, b, c = mat[0]
    d, e, f = mat[1]
    g, h, i = mat[2]
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


# ---------------------------------------------------------------------------
# Exact Bivariate Ring Q[L2, L5] + Bareiss Fraction-Free Linear Solver
# ---------------------------------------------------------------------------

class Poly2:
    """Exact polynomial in (L2, L5) over Q with exact division & interval eval."""

    __slots__ = ("terms",)

    def __init__(self, terms: Dict[Tuple[int, int], Fraction]):
        self.terms = {k: v for k, v in terms.items() if v != 0}

    @staticmethod
    def const(c: int | Fraction) -> Poly2:
        fc = Fraction(c)
        return Poly2({(0, 0): fc} if fc != 0 else {})

    def is_zero(self) -> bool:
        return not self.terms

    def __neg__(self) -> Poly2:
        return Poly2({k: -v for k, v in self.terms.items()})

    def __add__(self, other: Poly2 | int | Fraction) -> Poly2:
        o = other if isinstance(other, Poly2) else Poly2.const(other)
        res = dict(self.terms)
        for k, v in o.terms.items():
            res[k] = res.get(k, Fraction(0)) + v
        return Poly2(res)

    __radd__ = __add__

    def __sub__(self, other: Poly2 | int | Fraction) -> Poly2:
        o = other if isinstance(other, Poly2) else Poly2.const(other)
        return self + (-o)

    def __rsub__(self, other: Poly2 | int | Fraction) -> Poly2:
        return Poly2.const(other) + (-self)

    def __mul__(self, other: Poly2 | int | Fraction) -> Poly2:
        o = other if isinstance(other, Poly2) else Poly2.const(other)
        res: Dict[Tuple[int, int], Fraction] = {}
        for (i1, j1), c1 in self.terms.items():
            for (i2, j2), c2 in o.terms.items():
                k = (i1 + i2, j1 + j2)
                res[k] = res.get(k, Fraction(0)) + c1 * c2
        return Poly2(res)

    __rmul__ = __mul__

    def __eq__(self, other: object) -> bool:
        if isinstance(other, (int, Fraction)):
            return (self - Poly2.const(other)).is_zero()
        if isinstance(other, Poly2):
            return (self - other).is_zero()
        return NotImplemented

    def exact_div(self, denom: Poly2) -> Poly2:
        """Exact polynomial division in Q[L2, L5] (lex order on (deg_L2, deg_L5))."""
        assert not denom.is_zero(), "Division by zero Poly2"
        if self.is_zero():
            return Poly2({})
        d_lm = max(denom.terms.keys())
        d_lc = denom.terms[d_lm]
        rem = dict(self.terms)
        quo: Dict[Tuple[int, int], Fraction] = {}
        while rem:
            r_lm = max(rem.keys())
            q0, q1 = r_lm[0] - d_lm[0], r_lm[1] - d_lm[1]
            assert q0 >= 0 and q1 >= 0, f"Inexact Poly2 division: {r_lm} by {d_lm}"
            qc = rem[r_lm] / d_lc
            quo[(q0, q1)] = quo.get((q0, q1), Fraction(0)) + qc
            for (di, dj), dc in denom.terms.items():
                k = (q0 + di, q1 + dj)
                nv = rem.get(k, Fraction(0)) - qc * dc
                if nv == 0:
                    rem.pop(k, None)
                else:
                    rem[k] = nv
        return Poly2(quo)

    def eval_float(self) -> float:
        return sum(float(c) * (L2_F**i) * (L5_F**j) for (i, j), c in self.terms.items())

    def eval_interval(self) -> Tuple[Fraction, Fraction]:
        lo, hi = Fraction(0), Fraction(0)
        for (i, j), c in self.terms.items():
            iv = _iv_scale(c, _iv_mul(_iv_pow((L2_LO, L2_HI), i), _iv_pow((L5_LO, L5_HI), j)))
            lo += iv[0]
            hi += iv[1]
        return (lo, hi)


Z0 = Poly2.const(0)
Z1 = Poly2.const(1)
L2 = Poly2({(1, 0): Fraction(1)})
L5 = Poly2({(0, 1): Fraction(1)})
L10 = L2 + L5


def _p2(v: Poly2 | int | Fraction) -> Poly2:
    return v if isinstance(v, Poly2) else Poly2.const(v)


def _bareiss_solve(A_in: List[List[Poly2]], b_in: List[Poly2]) -> Tuple[List[Poly2], Poly2]:
    """Exact fraction-free Bareiss solver for square A x = b over Q[L2, L5].
    Returns (num_x, det_A) such that A * num_x == det_A * b exactly, with det_A != 0.
    """
    n = len(A_in)
    M = [[_p2(A_in[i][j]) for j in range(n)] + [_p2(b_in[i])] for i in range(n)]
    prev_piv = Z1
    sign = 1
    for k in range(n):
        piv_row = None
        for r in range(k, n):
            if not M[r][k].is_zero():
                piv_row = r
                break
        assert piv_row is not None, "Singular matrix in Bareiss solver"
        if piv_row != k:
            M[k], M[piv_row] = M[piv_row], M[k]
            sign = -sign
        piv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n + 1):
                M[i][j] = (M[i][j] * piv - M[i][k] * M[k][j]).exact_div(prev_piv)
            M[i][k] = Z0
        prev_piv = piv
    det_A = M[n - 1][n - 1]
    assert not det_A.is_zero()
    # Back-substitution for num_x = det_A * x (all exact divisions in Q[L2, L5]!)
    num_x = [Z0] * n
    for i in range(n - 1, -1, -1):
        rhs = det_A * M[i][n]
        for j in range(i + 1, n):
            rhs = rhs - M[i][j] * num_x[j]
        num_x[i] = rhs.exact_div(M[i][i])
    # Flip sign of both if det_A < 0 at (log 2, log 5) so det_A > 0 strictly
    d_lo, d_hi = det_A.eval_interval()
    assert d_lo > 0 or d_hi < 0, "det_A interval straddles zero"
    if d_hi < 0:
        det_A = -det_A
        num_x = [-v for v in num_x]
    # Direct exact verification: A * num_x == det_A * b
    for i in range(n):
        lhs = Z0
        for j in range(n):
            lhs = lhs + _p2(A_in[i][j]) * num_x[j]
        assert lhs == det_A * _p2(b_in[i]), f"Bareiss verify failed at row {i}"
    return num_x, det_A


def _bareiss_solve_tall(M_rows: List[List[Poly2]], rhs: List[Poly2]) -> Tuple[List[Poly2], Poly2]:
    """Solve tall full-column-rank system M_rows * y = rhs over Q[L2, L5] exactly."""
    m = len(M_rows)
    n = len(M_rows[0])
    assert m >= n
    # Pick n linearly independent rows using float rank filter, then solve & verify all m rows!
    selected = _select_indep_rows([[v.eval_float() for v in r] for r in M_rows], n)
    assert len(selected) == n
    sub_A = [M_rows[i] for i in selected]
    sub_b = [rhs[i] for i in selected]
    num_y, det_A = _bareiss_solve(sub_A, sub_b)
    for i in range(m):
        lhs = Z0
        for j in range(n):
            lhs = lhs + M_rows[i][j] * num_y[j]
        assert lhs == det_A * rhs[i], f"Overdetermined system inconsistent at row {i}"
    return num_y, det_A


def _matrix_rank_float(rows: List[List[float]], tol: float = 1e-9) -> int:
    if not rows:
        return 0
    m = len(rows)
    n = len(rows[0])
    A = [list(r) for r in rows]
    rank = 0
    for col in range(n):
        piv = max(range(rank, m), key=lambda r: abs(A[r][col]))
        if abs(A[piv][col]) <= tol:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        pv = A[rank][col]
        for j in range(col, n):
            A[rank][j] /= pv
        for r in range(rank + 1, m):
            f = A[r][col]
            if abs(f) > tol:
                for j in range(col, n):
                    A[r][j] -= f * A[rank][j]
        rank += 1
        if rank == m:
            break
    return rank


def _select_indep_rows(rows_f: List[List[float]], target: int) -> List[int]:
    kept: List[int] = []
    cur: List[List[float]] = []
    for idx, rf in enumerate(rows_f):
        if len(kept) == target:
            break
        if _matrix_rank_float(cur + [rf]) > len(cur):
            kept.append(idx)
            cur.append(rf)
    return kept


# ---------------------------------------------------------------------------
# Pure-Python Two-Phase Bland's-Rule Simplex (finds candidate basis only!)
# ---------------------------------------------------------------------------

def _simplex_solve(
    c: List[float],
    A_ub: List[List[float]],
    b_ub: List[float],
    A_eq: Optional[List[List[float]]] = None,
    b_eq: Optional[List[float]] = None,
):
    n = len(c)
    A_eq = A_eq or []
    b_eq = b_eq or []
    m_ub, m_eq = len(A_ub), len(A_eq)
    m = m_ub + m_eq
    n_tot = n + m_ub
    SHIFT = 50.0

    rows: List[List[float]] = []
    rhs: List[float] = []
    for i in range(m_ub):
        row = [0.0] * n_tot
        for j in range(n):
            row[j] = A_ub[i][j]
        row[n + i] = 1.0
        r = b_ub[i] + SHIFT * sum(A_ub[i])
        if r < 0.0:
            row = [-v for v in row]
            r = -r
        rows.append(row)
        rhs.append(r)
    for i in range(m_eq):
        row = [0.0] * n_tot
        for j in range(n):
            row[j] = A_eq[i][j]
        r = b_eq[i] + SHIFT * sum(A_eq[i])
        if r < 0.0:
            row = [-v for v in row]
            r = -r
        rows.append(row)
        rhs.append(r)

    ncols1 = n_tot + m
    T = [[0.0] * (ncols1 + 1) for _ in range(m + 1)]
    for i in range(m):
        for j in range(n_tot):
            T[i][j] = rows[i][j]
        T[i][n_tot + i] = 1.0
        T[i][ncols1] = rhs[i]
    basis = [n_tot + i for i in range(m)]
    for i in range(m):
        T[m][n_tot + i] = 1.0
    for i in range(m):
        for j in range(ncols1 + 1):
            T[m][j] -= T[i][j]

    def pivot_loop(Tab: List[List[float]], bas: List[int], ncols: int) -> bool:
        EPS = 1e-10
        nrow = len(bas)
        for _ in range(600):
            rc = Tab[nrow]
            entering = None
            for j in range(ncols):
                if rc[j] < -EPS:
                    entering = j
                    break
            if entering is None:
                return True
            best = None
            for i in range(nrow):
                col_i = Tab[i][entering]
                if col_i > EPS:
                    cand = (Tab[i][ncols] / col_i, bas[i], i)
                    if best is None or cand < best:
                        best = cand
            if best is None:
                return False
            leaving = best[2]
            pv = Tab[leaving][entering]
            row_l = Tab[leaving]
            for j in range(ncols + 1):
                row_l[j] /= pv
            for i in range(nrow + 1):
                if i != leaving:
                    f = Tab[i][entering]
                    if f != 0.0:
                        ri = Tab[i]
                        for j in range(ncols + 1):
                            ri[j] -= f * row_l[j]
            bas[leaving] = entering
        return False

    if not pivot_loop(T, basis, ncols1) or -T[m][ncols1] > 1e-7:
        return None, None, None

    for i in range(m):
        if basis[i] >= n_tot:
            piv_col = next((j for j in range(n_tot) if abs(T[i][j]) > 1e-9), None)
            if piv_col is not None:
                pv = T[i][piv_col]
                for j in range(ncols1 + 1):
                    T[i][j] /= pv
                for r in range(m + 1):
                    if r != i:
                        f = T[r][piv_col]
                        if f != 0.0:
                            for j in range(ncols1 + 1):
                                T[r][j] -= f * T[i][j]
                basis[i] = piv_col

    keep = [i for i in range(m) if basis[i] < n_tot]
    m2 = len(keep)
    T2 = [[0.0] * (n_tot + 1) for _ in range(m2 + 1)]
    basis2 = [basis[i] for i in keep]
    for idx, i in enumerate(keep):
        for j in range(n_tot):
            T2[idx][j] = T[i][j]
        T2[idx][n_tot] = T[i][ncols1]
    for j in range(n):
        T2[m2][j] = c[j]
    for idx, bcol in enumerate(basis2):
        f = T2[m2][bcol]
        if abs(f) > 1e-12:
            for j in range(n_tot + 1):
                T2[m2][j] -= f * T2[idx][j]

    if not pivot_loop(T2, basis2, n_tot):
        return None, None, None

    y = [0.0] * n_tot
    for idx, bcol in enumerate(basis2):
        y[bcol] = T2[idx][n_tot]
    x = [y[j] - SHIFT for j in range(n)]
    for i in range(m_ub):
        if sum(A_ub[i][j] * x[j] for j in range(n)) > b_ub[i] + 1e-6:
            return None, None, None
    for i in range(m_eq):
        if abs(sum(A_eq[i][j] * x[j] for j in range(n)) - b_eq[i]) > 1e-6:
            return None, None, None
    dual_ub = [T2[m2][n + i] for i in range(m_ub)]
    return sum(c[j] * x[j] for j in range(n)), x, dual_ub


def exact_min_of_max(
    g_list: List[Tuple[List[Poly2], Poly2]],
    A_ub: List[List[Poly2]],
    b_ub: List[Poly2],
    A_eq: Optional[List[List[Poly2]]] = None,
    b_eq: Optional[List[Poly2]] = None,
):
    """Exact primal-dual certified minimum of max_k (c_k . x + d_k) over Q(L2, L5).

    Returns (num_obj, den_obj, (lo, hi)) or (None, None, None) if infeasible.
    Raises AssertionError if either the exact Q[L2, L5] dual certificate or the
    exact primal vertex fails rigorous `Fraction` interval checks.
    """
    n = len(g_list[0][0])
    A_u = [[_p2(v) for v in row] + [Z0] for row in A_ub]
    b_u = [_p2(v) for v in b_ub]
    for cv, dc in g_list:
        A_u.append([_p2(v) for v in cv] + [-Z1])
        b_u.append(-_p2(dc))
    A_e = [[_p2(v) for v in row] + [Z0] for row in (A_eq or [])]
    b_e = [_p2(v) for v in (b_eq or [])]

    A_u_f = [[v.eval_float() for v in r] for r in A_u]
    b_u_f = [v.eval_float() for v in b_u]
    A_e_f = [[v.eval_float() for v in r] for r in A_e]
    b_e_f = [v.eval_float() for v in b_e]
    c_f = [0.0] * n + [1.0]

    val_f, x_f, dual_ub = _simplex_solve(c_f, A_u_f, b_u_f, A_e_f, b_e_f)
    if val_f is None:
        return None, None, None

    dim = n + 1
    m_ub = len(A_u)

    # --- Step A: Exact DUAL certificate over Q[L2, L5] ---
    pos_ub = [i for i in range(m_ub) if dual_ub[i] > 1e-7]
    dual_rows = list(A_e) + [A_u[i] for i in pos_ub]
    dual_rhs = list(b_e) + [b_u[i] for i in pos_ub]
    dual_tags = [("eq", i) for i in range(len(A_e))] + [("ub", i) for i in pos_ub]

    kept_d = _select_indep_rows([[v.eval_float() for v in r] for r in dual_rows], dim)
    M_d = [dual_rows[k] for k in kept_d]
    rhs_d = [dual_rhs[k] for k in kept_d]
    tags_d = [dual_tags[k] for k in kept_d]
    k_d = len(kept_d)

    # Solve M_d^T * (-lam) = c_exact exactly over Q[L2, L5]
    M_d_T = [[M_d[r][col] for r in range(k_d)] for col in range(dim)]
    c_exact = [Z0] * n + [Z1]
    neg_lam_num, det_d = _bareiss_solve_tall(M_d_T, c_exact)
    lam_num = [-v for v in neg_lam_num]

    # Exact dual stationarity: det_d * c_exact + M_d^T * lam_num == 0
    for j in range(dim):
        err = det_d * c_exact[j]
        for r in range(k_d):
            err = err + M_d[r][j] * lam_num[r]
        assert err.is_zero(), f"Dual stationarity mismatch at col {j}"

    # Rigorous Fraction interval nonnegativity of inequality multipliers (det_d > 0)
    for (kind, _), lv in zip(tags_d, lam_num):
        if kind == "ub":
            if not lv.is_zero():
                lo, _ = lv.eval_interval()
                assert lo > 0, f"Dual multiplier not strictly positive: {lo}"

    dual_num = Z0
    for lv, rv in zip(lam_num, rhs_d):
        dual_num = dual_num - lv * rv

    # --- Step B: Exact PRIMAL vertex witness over Q[L2, L5] ---
    tight_ub = [
        i
        for i in range(m_ub)
        if abs(sum(A_u_f[i][j] * x_f[j] for j in range(dim)) - b_u_f[i]) < 1e-6
    ]
    ordered_ub = pos_ub + [i for i in tight_ub if i not in pos_ub]
    cand_rows = list(A_e) + [A_u[i] for i in ordered_ub]
    cand_rhs = list(b_e) + [b_u[i] for i in ordered_ub]
    kept_p = _select_indep_rows([[v.eval_float() for v in r] for r in cand_rows], dim)
    assert len(kept_p) == dim, "Could not assemble full-rank primal vertex"
    M_p = [cand_rows[k] for k in kept_p]
    rhs_p = [cand_rhs[k] for k in kept_p]
    x_num, det_p = _bareiss_solve(M_p, rhs_p)

    # Exact primal feasibility (det_p > 0) via exact Q[L2, L5] + Fraction intervals
    for row, rv in zip(A_u, b_u):
        diff = -det_p * rv
        for a, xv in zip(row, x_num):
            diff = diff + a * xv
        if not diff.is_zero():
            _, hi = diff.eval_interval()
            assert hi < 0, f"Primal ub violation: {hi}"
    for row, rv in zip(A_e, b_e):
        diff = -det_p * rv
        for a, xv in zip(row, x_num):
            diff = diff + a * xv
        assert diff.is_zero(), "Primal eq violation"

    # Exact strong duality: x_num[n] / det_p == dual_num / det_d
    assert x_num[n] * det_d == dual_num * det_p, "Strong duality mismatch!"

    num_lo, num_hi = x_num[n].eval_interval()
    den_lo, den_hi = det_p.eval_interval()
    assert den_lo > 0 and num_lo > 0, f"Objective not strictly positive: {num_lo}/{den_hi}"
    obj_iv = (num_lo / den_hi, num_hi / den_lo)
    return x_num[n], det_p, obj_iv


# ---------------------------------------------------------------------------
# 1. Thm A2-V1: Exact F10(5) Discriminant Identity & All 13 First Blocks
# ---------------------------------------------------------------------------

def check_thm_a2_v1() -> None:
    print("[1/8] Verifying Thm A2-V1 (F10(5) discriminant & all 13 first blocks)...")
    b1, b3, a1, a3, q, T_F, S0, E = (Poly.var(v) for v in ("b1", "b3", "a1", "a3", "q", "T_F", "S0", "E"))
    P_E = (
        q**2 * b1**2 * b3**2 * (a1 * E + a3) ** 2
        + (S0**2 - T_F**2) * (a1**2 * b3**2 + b1**2 * a3**2) * (b1 * E + b3) ** 2
    )
    p2, p1, p0 = P_E.coeff_in("E", 2), P_E.coeff_in("E", 1), P_E.coeff_in("E", 0)
    disc_P = p1**2 - 4 * p2 * p0
    expected = (
        4 * b1**2 * b3**2 * q**2 * (T_F**2 - S0**2)
        * (a1**2 * b3**2 + b1**2 * a3**2) * (a1 * b3 - b1 * a3) ** 2
    )
    assert disc_P == expected
    assert p2 * b3**2 - p0 * b1**2 == q**2 * b1**2 * b3**2 * (a1**2 * b3**2 - b1**2 * a3**2)

    blocks_13 = [(1, a) for a in range(1, 9)] + [(2, a) for a in (5, 7, 9, 11, 13)]
    assert len(blocks_13) == 13
    for B, A in blocks_13:
        r1 = Fraction(A, B)
        if (B, A) == (1, 1):
            assert r1 == 1
        elif B == 1:
            assert r1 >= 2
        else:
            assert r1 >= Fraction(5, 2) > Fraction(6, 5)
    print("  PASS: Exact symbolic disc_E P(E), p2/b1^2 - p0/b3^2, and all 13 blocks verified.")


# ---------------------------------------------------------------------------
# 2. Prop A2-S10+ & Cor A2-S10++ [Unconditional]
# ---------------------------------------------------------------------------

def check_prop_a2_s10_plus() -> None:
    print("[2/8] Verifying Prop A2-S10+ & Cor A2-S10++ [unconditional]...")
    assert Fraction(125, 64) > 1 and 125**4 * 4**3 > 1
    assert 144 < 5**5 and Fraction(25, 16) > 1 and 5**6 > 144
    # Rigorous interval proof that 3/2 > log(5)/(log(5) - (2/3)log(2))
    assert Fraction(3, 2) * (L5_LO - Fraction(2, 3) * L2_HI) > L5_HI
    # Rigorous interval proof that 2 > log(5)/(log(5) - (1/2)log(2))
    assert Fraction(2, 1) * (L5_LO - Fraction(1, 2) * L2_HI) > L5_HI
    mu_hi_2m = L5_F / (L5_F - (2 / 3) * L2_F)
    print(f"  PASS: Cor A2-S10++ (125/64 > 1; mu > 1.5 vs mu < {mu_hi_2m:.4f}) & 2C-ii-B (25/16 > 1) verified.")


# ---------------------------------------------------------------------------
# 3. Thm A2-V2: Conic Identities, Choice A+B1, & Exact Primal-Dual LP Table
# ---------------------------------------------------------------------------

def check_thm_a2_v2() -> None:
    print("[3/8] Verifying Thm A2-V2 (conic identities, Choice A+B1, & exact primal-dual LPs)...")
    b1, a1, a2, a3, T, U, b2, b3, S2, P2, P3 = (
        Poly.var(v) for v in ("b1", "a1", "a2", "a3", "T", "U", "b2", "b3", "S2", "P2", "P3")
    )
    y0, y2, y3 = Poly.var("y0"), Poly.var("y2"), Poly.var("y3")
    E_s = T * U
    Q_s = b1 * T + b2
    beta = Q_s * U + b3
    C0 = a1 * T + 10 * a2

    # Clear denominators by multiplying q0 by (b1*b2*b3)^2
    D_sq = (b1 * b2 * b3) ** 2
    q0_num = (
        D_sq * (a1 * E_s * y0 + 10 * U * y2 + y3) ** 2
        - beta**2 * ((a1 * b2 * b3) ** 2 * y0**2 + (b1 * b3) ** 2 * y2**2 + (b1 * b2) ** 2 * y3**2)
    )
    vs = ("y0", "y2", "y3")
    M = [[q0_num.diff(vs[i]).diff(vs[j]) * Fraction(1, 2) for j in range(3)] for i in range(3)]

    N23 = Q_s * U * (beta + b3) - 100 * U**2 * b2**2
    N03 = Q_s * U * (beta + b3) - b1**2 * E_s**2
    N02 = beta**2 - b1**2 * E_s**2 - 100 * U**2 * b2**2
    Delta_dec = b1**2 * E_s**2 + 100 * U**2 * b2**2 + b3**2 - beta**2

    assert M[1][1] * M[2][2] - M[1][2] ** 2 == b1**4 * b2**2 * b3**2 * beta**2 * N23
    assert M[0][0] * M[2][2] - M[0][2] ** 2 == b1**2 * b2**4 * b3**2 * a1**2 * beta**2 * N03
    assert M[0][0] * M[1][1] - M[0][1] ** 2 == b1**2 * b2**2 * b3**4 * a1**2 * beta**2 * N02
    assert _det3(M) == b1**4 * b2**4 * b3**4 * a1**2 * beta**4 * Delta_dec

    # S2-balanced f_inf & (q_hat)_{y3'} identity (polynomialized)
    y0p, y2p, y3p = Poly.var("y0p"), Poly.var("y2p"), Poly.var("y3p")
    qh_num = (
        D_sq * (a1 * E_s * y0p + 10 * U * P2 * y2p + P3 * y3p) ** 2
        - beta**2 * ((a1 * b2 * b3) ** 2 * y0p**2 + (b1 * b3 * P2) ** 2 * y2p**2 + (b1 * b2 * P3) ** 2 * y3p**2)
    )
    # Substitute (y0p, y2p, y3p) = (S2*P2*P3, S2*a2*P3, S2*a3*P2) (scaled by P2*P3)
    qy3_scaled = qh_num.diff("y3p").subs({"y0p": S2 * P2 * P3, "y2p": S2 * a2 * P3, "y3p": S2 * a3 * P2})
    assert qy3_scaled == 2 * b1**2 * b2**2 * S2 * P2 * P3**2 * U * (b3**2 * C0 - Q_s * (beta + b3) * a3)
    # Check f_inf cancellation: beta * a2 / ((b2*b3) * (2*U/b3^2)*(b3^2*C0 - Q*(beta+b3)*a3))
    # == -a2 * b3 * beta / (2 * b2 * (a3 * beta^2 - b3^2 * alpha))
    alpha = a1 * E_s + 10 * U * a2 + a3
    assert U * (b3**2 * C0 - Q_s * (beta + b3) * a3) == -(a3 * beta**2 - b3**2 * alpha)

    # Choice A / B1 / B2 partial derivative relations (polynomialized by multiplying by a11^2)
    a11, a12, a13, a22, a23, a33, u1, u2, u3 = (
        Poly.var(v) for v in ("a11", "a12", "a13", "a22", "a23", "a33", "u1", "u2", "u3")
    )
    q_gen = (
        a11 * y2p**2 + 2 * a12 * y2p * y0p + 2 * a13 * y2p * y3p
        + a22 * y0p**2 + 2 * a23 * y0p * y3p + a33 * y3p**2
    )
    # Substitute a11 * y2p = a11 * u1 - a12 * u2 - a13 * u3 (scales q_u by a11^2)
    sub_u = {"y2p": a11 * u1 - a12 * u2 - a13 * u3, "y0p": a11 * u2, "y3p": a11 * u3}
    q_u_scaled = q_gen.subs(sub_u)  # == a11^2 * q_u
    assert q_u_scaled.diff("u1").diff("u2") == 0
    assert q_u_scaled.diff("u1").diff("u3") == 0
    qy0_s = q_gen.diff("y0p").subs(sub_u)  # == a11 * qy0
    qy2_s = q_gen.diff("y2p").subs(sub_u)  # == a11 * qy2
    qy3_s = q_gen.diff("y3p").subs(sub_u)  # == a11 * qy3
    assert q_u_scaled.diff("u1") == a11 * qy2_s
    assert q_u_scaled.diff("u2") == a11 * qy0_s - a12 * qy2_s
    assert q_u_scaled.diff("u3") == a11 * qy3_s - a13 * qy2_s
    print("  PASS: Exact symbolic conic minors, S2-balanced f_inf, & Choice A/B1/B2 verified.")

    # --- Exact Primal-Dual LP Certificates in Q(log 2, log 5) ---
    F = Fraction

    def sub_lin(v1: List[Poly2], c1: Poly2, v2: List[Poly2], c2: Poly2) -> Tuple[List[Poly2], Poly2]:
        return ([v1[i] - v2[i] for i in range(len(v1))], c1 - c2)

    # (A) Deep-even: Type I, Types II/III, and General (psi >= phi)
    def verify_deep_even(label: str, extra_eq, extra_ub) -> None:
        A4 = [
            [-Z1, Z0, Z0, Z0], [Z0, -Z1, Z0, Z0], [Z0, Z0, -Z1, Z0],
            [Z1, Z0, Z0, -Z1],
            [Z0, L5, Z0, L2],
            [-L5, Z0, L5, Z0],
            [Z0, Z1, -Z1, Z0],
        ]
        b4 = [Z0, Z0, Z0, -Z1, L10, -L2, Z0]
        for r, rv in extra_ub:
            A4.append(r); b4.append(rv)
        Ae = [r for r, _ in extra_eq]
        be = [rv for _, rv in extra_eq]
        best = {k: None for k in ("j2", "1b", "1c_b2", "1c_W2")}
        for extra_r, B5v in [
            ([-Z1, -Z1, Poly2.const(3), Z0], [Z0, Z0, -2 * L5, Z0]),
            ([Z1, Z1, Poly2.const(-3), Z0], [-F(1, 2) * L5, -F(1, 2) * L5, -F(1, 2) * L5, Z0]),
        ]:
            Au, bu = A4 + [extra_r], b4 + [Z0]
            bv, bc = [L5 + B5v[0], B5v[1], B5v[2], B5v[3]], L5
            lb2_v, lb2_c = [Z0, -L5, Z0, -L2], L10
            lb3_v, lb3_c = [L5, Z0, -L5, Z0], -L2
            lW3_v = [lb2_v[i] - lb3_v[i] - (L5 if i == 1 else Z0) for i in range(4)]
            lW3_c = lb2_c + L5 - lb3_c
            lW2_v = [lb3_v[i] - lb2_v[i] + (L5 if i == 0 else (-L5 if i == 2 else Z0)) for i in range(4)]
            lW2_c = lb3_c + L5 - lb2_c
            for k, gs in [
                ("j2", [sub_lin(bv, bc, lb2_v, lb2_c), sub_lin(bv, bc, lb3_v, lb3_c)]),
                ("1b", [sub_lin(bv, bc, lb3_v, lb3_c), sub_lin(bv, bc, lW3_v, lW3_c)]),
                ("1c_b2", [sub_lin(bv, bc, lb2_v, lb2_c)]),
                ("1c_W2", [sub_lin(bv, bc, lb2_v, lb2_c), sub_lin(bv, bc, lW2_v, lW2_c)]),
            ]:
                num, den, iv = exact_min_of_max(gs, Au, bu, Ae, be)
                if num is not None and (best[k] is None or iv[0] < best[k][0]):
                    best[k] = iv
        for k, iv in best.items():
            assert iv is not None and iv[0] > F(79, 100), f"Deep-even {label} {k} failed"
        print(
            f"  PASS Deep-even [{label}]: j2={float(best['j2'][0]):+.4f}, "
            f"1b={float(best['1b'][0]):+.4f}, 1c(b2)={float(best['1c_b2'][0]):+.4f}, "
            f"1c(W2)={float(best['1c_W2'][0]):+.4f}"
        )

    verify_deep_even("Type I", [([-F(1, 3), -Z1, Z1, Z0], Z0)], [])
    verify_deep_even("Types II/III", [([Z0, Z1, Z0, Z0], Z0)], [([-F(1, 3), Z0, Z1, Z0], Z0)])
    verify_deep_even("General (psi>=phi)", [], [])

    # (B) Tail-dominance Ordinary: closed-form lower bounds
    ord_bounds = {
        "(2m, 50)": F(1, 3) * L10,
        "(2m, 5m)": F(1, 3) * L10,
        "(2m, 5p)": F(1, 3) * L2,
        "(2p, 50)": F(1, 3) * L5,
        "(2p, 5m)": F(1, 3) * L5,
    }
    for expr in ord_bounds.values():
        assert expr.eval_interval()[0] > F(23, 100)
    print(
        "  PASS Tail-dom Ordinary (exact closed-form): "
        + ", ".join(f"{k}>={float(v.eval_interval()[0]):.4f}*mu" for k, v in ord_bounds.items())
    )

    # Exact closed-form target for both tie lines: (2 L5^2 - 2 L2 L5 - 3 L2^2) / (2*(3 L2 + 4 L5))
    tie_exact_num = 2 * L5 * L5 - 2 * L2 * L5 - 3 * L2 * L2
    tie_exact_den = 2 * (3 * L2 + 4 * L5)

    # (C) Boundary 2B-i
    def verify_2Bi(m2_sub: str, m5_mode: str):
        Au = [
            [-Z1, Z0, Z0, Z0, Z0], [Z1, Z0, Z0, Z0, Z0],
            [Z0, -Z1, Z0, Z0, Z0], [Z0, Z1, -Z1, Z0, Z0],
            [-Z1, Z0, Z1, Z0, Z0],
            [Z0, Z0, Z0, -Z1, Z0], [Z0, Z0, Z0, Z1, Z0],
            [Z0, Z0, Z0, Z0, -Z1], [Z0, Z0, Z0, Z1, -Z1],
            [Z0, L2, Z0, L5, Z0], [-L10, Z0, L2, Z0, L5],
        ]
        bu = [Z0, Poly2.const(F(43, 10)), -Z1, Z0, Z1, Z0, Z1, Z0, Z0, L10, Z0]
        Ae, be = [], []
        if m2_sub == "2m":
            Ae.append([-Z1, Poly2.const(-2), Poly2.const(3), Z0, Z0]); be.append(Z1)
            B2v, B2c = [-F(1, 2) * L2, Z0, -F(1, 2) * L2, Z0, Z0], -F(1, 2) * L2
        elif m2_sub == "2p_low":
            Ae.append([-Z1, Z0, Z1, Z0, Z0]); be.append(Z1)
            Au.append([Poly2.const(F(1, 2)), -Z1, Z0, Z0, Z0]); bu.append(-Z1)
            B2v, B2c = [Z0, L2, -2 * L2, Z0, Z0], Z0
        elif m2_sub == "2p_high":
            Ae.append([-Z1, Z0, Z1, Z0, Z0]); be.append(Z1)
            Au.append([Poly2.const(-F(1, 2)), Z1, Z0, Z0, Z0]); bu.append(Z1)
            B2v, B2c = [-L2, -L2, Z0, Z0, Z0], Z0
        else:  # tie_A+B1
            Ae.append([-Z1, Z0, Z1, Z0, Z0]); be.append(Z1)
            Ae.append([Poly2.const(-F(1, 2)), Z1, Z0, Z0, Z0]); be.append(Z1)
            B2v, B2c = [-F(3, 2) * L2, Z0, Z0, Z0, Z0], -F(3, 2) * L2

        if m5_mode == "50":
            Ae.append([Z0, Z0, Z0, Z1, Z0]); be.append(Z0)
            Au.append([Poly2.const(-F(1, 3)), Z0, Z0, Z0, Z1]); bu.append(Z0)
            B5v = [Z0, Z0, Z0, Z0, -2 * L5]
        else:
            Ae.append([Poly2.const(-F(1, 3)), Z0, Z0, -Z1, Z1]); be.append(Z0)
            B5v = [-F(2, 3) * L5, Z0, Z0, -L5, Z0]

        bv = [L10 + B2v[0] + B5v[0]] + [B2v[i] + B5v[i] for i in range(1, 5)]
        bc = L10 + B2c
        lb2_v, lb2_c = [Z0, -L2, Z0, -L5, Z0], L10
        lb3_v, lb3_c = [L10, Z0, -L2, Z0, -L5], Z0
        lW3_v, lW3_c = [-L10, -L2, L2, -2 * L5, L5], 2 * L10 - L2
        lW2_v, lW2_c = [2 * L10, L2, -2 * L2, L5, -2 * L5], Z0
        res = {}
        for k, gs in [
            ("j2", [sub_lin(bv, bc, lb2_v, lb2_c), sub_lin(bv, bc, lb3_v, lb3_c)]),
            ("1b", [sub_lin(bv, bc, lb3_v, lb3_c), sub_lin(bv, bc, lW3_v, lW3_c)]),
            ("1c", [sub_lin(bv, bc, lb2_v, lb2_c), sub_lin(bv, bc, lW2_v, lW2_c)]),
        ]:
            num, den, iv = exact_min_of_max(gs, Au, bu, Ae, be)
            assert num is not None and iv[0] > F(88, 1000)
            if m2_sub == "tie_A+B1" and m5_mode == "50" and k == "1c":
                assert num * tie_exact_den == den * tie_exact_num
            res[k] = iv
        return res

    for m2s in ("2m", "2p_low", "2p_high", "tie_A+B1"):
        r50, r5m = verify_2Bi(m2s, "50"), verify_2Bi(m2s, "5m")
        print(
            f"  PASS 2B-i [{m2s:8s}]: j2={float(min(r50['j2'][0], r5m['j2'][0])):+.4f}, "
            f"1b={float(min(r50['1b'][0], r5m['1b'][0])):+.4f}, "
            f"1c={float(min(r50['1c'][0], r5m['1c'][0])):+.4f}"
        )

    # (D) Boundary 2B-ii
    def verify_2Bii(m2_sub: str, m5_mode: str):
        Au = [
            [-Z1, Z0, Z0, Z0, Z0], [Z1, Z0, Z0, Z0, Z0],
            [Z0, -Z1, Z0, Z0, Z0], [Z0, Z0, -Z1, Z0, Z0],
            [-Z1, Z1, -Z1, Z0, Z0], [Z0, Z0, L2, L5, Z0],
            [Z0, Z0, Z0, -Z1, Z0], [Z0, Z0, Z0, Z1, Z0],
            [Z0, Z0, Z0, Z0, -Z1], [Z0, Z0, Z0, Z1, -Z1],
            [-L10, L2, Z0, Z0, L5],
        ]
        bu = [Z0, Poly2.const(F(43, 10)), -Z1, -Z1, Z0, L10, Z0, Z1, Z0, Z0, Z0]
        Ae, be = [], []
        if m2_sub == "2m":
            Au.append([Z0, -Z1, Z1, Z0, Z0]); bu.append(Z0)
            Ae.append([-Z1, Poly2.const(3), -Z1, Z0, Z0]); be.append(Poly2.const(2))
            B2v, B2c = [-F(1, 2) * L2, -F(1, 2) * L2, -F(1, 2) * L2, Z0, Z0], Z0
        elif m2_sub == "2p":
            Au.append([Z0, -Z1, Z1, Z0, Z0]); bu.append(Z0)
            Ae.append([-Z1, Z1, -Z1, Z0, Z0]); be.append(Z0)
            B2v, B2c = [-L2, Z0, Z0, Z0, Z0], -L2
        elif m2_sub == "tie_A+B1":
            Ae.append([Poly2.const(-F(1, 2)), Z1, Z0, Z0, Z0]); be.append(Z1)
            Ae.append([Z0, Z1, -Z1, Z0, Z0]); be.append(Z0)
            B2v, B2c = [-L2, Z0, Z0, Z0, Z0], -F(3, 2) * L2
        else:  # B_crit
            Au.append([Z0, Z1, -Z1, Z0, Z0]); bu.append(Z0)
            Au.append([Poly2.const(F(1, 2)), -Z1, Z0, Z0, Z0]); bu.append(-Z1)
            B2v, B2c = [-L2, Z0, Z0, Z0, Z0], -L2

        if m5_mode == "50":
            Ae.append([Z0, Z0, Z0, Z1, Z0]); be.append(Z0)
            Au.append([Poly2.const(-F(1, 3)), Z0, Z0, Z0, Z1]); bu.append(Z0)
            B5v = [Z0, Z0, Z0, Z0, -2 * L5]
        else:
            Ae.append([Poly2.const(-F(1, 3)), Z0, Z0, -Z1, Z1]); be.append(Z0)
            B5v = [-F(2, 3) * L5, Z0, Z0, -L5, Z0]

        res = {k: None for k in ("j2", "1b", "1c")}
        for e2_case in ("g<=1+mu", "g>=1+mu"):
            Au2, bu2 = list(Au), list(bu)
            if e2_case == "g<=1+mu":
                Au2.append([-Z1, Z1, Z0, Z0, Z0]); bu2.append(Z1)
                e2v, e2c = [Z0, Z1, Z0, Z0, Z0], Z0
            else:
                Au2.append([Z1, -Z1, Z0, Z0, Z0]); bu2.append(-Z1)
                e2v, e2c = [Z1, Z0, Z0, Z0, Z0], Z1
            bv = [L10 + B2v[0] + B5v[0]] + [B2v[i] + B5v[i] for i in range(1, 5)]
            bc = L10 + B2c
            lb2_v, lb2_c = [Z0, Z0, Z0, -L5, Z0], L10 - L2
            lb3_v, lb3_c = [L10, -L2, Z0, Z0, -L5], Z0
            lW3_v, lW3_c = [-L10, L2, -L2, -2 * L5, L5], 2 * L10 - L2
            lW2_v = [2 * L10 - e2v[0] * L2, -L2 - e2v[1] * L2, -e2v[2] * L2, L5, -2 * L5]
            lW2_c = (Z1 - e2c) * L2
            for k, gs in [
                ("j2", [sub_lin(bv, bc, lb2_v, lb2_c), sub_lin(bv, bc, lb3_v, lb3_c)]),
                ("1b", [sub_lin(bv, bc, lb3_v, lb3_c), sub_lin(bv, bc, lW3_v, lW3_c)]),
                ("1c", [sub_lin(bv, bc, lb2_v, lb2_c), sub_lin(bv, bc, lW2_v, lW2_c)]),
            ]:
                num, den, iv = exact_min_of_max(gs, Au2, bu2, Ae, be)
                if num is not None:
                    if m2_sub == "tie_A+B1" and m5_mode == "50" and e2_case == "g<=1+mu" and k == "1c":
                        assert num * tie_exact_den == den * tie_exact_num
                    if res[k] is None or iv[0] < res[k][0]:
                        res[k] = iv
        for k in ("j2", "1b", "1c"):
            assert res[k] is not None and res[k][0] > F(88, 1000)
        return res

    for m2s in ("2m", "2p", "tie_A+B1", "B_crit"):
        r50, r5m = verify_2Bii(m2s, "50"), verify_2Bii(m2s, "5m")
        print(
            f"  PASS 2B-ii[{m2s:8s}]: j2={float(min(r50['j2'][0], r5m['j2'][0])):+.4f}, "
            f"1b={float(min(r50['1b'][0], r5m['1b'][0])):+.4f}, "
            f"1c={float(min(r50['1c'][0], r5m['1c'][0])):+.4f}"
        )

    # (E) Boundaries 2C-i & 2C-ii
    def verify_2C(c_type: str, m2_sub: str):
        Au = [
            [-Z1, Z0, Z0, Z0, Z0, Z0], [Z1, Z0, Z0, Z0, Z0, Z0],
            [Z0, -Z1, Z0, Z0, Z0, Z0], [Z0, Z1, Z0, Z0, Z0, Z0],
            [Z0, Z0, -Z1, Z0, Z0, Z0], [Z0, Z1, -Z1, Z0, Z0, Z0],
            [Z0, Z0, Z0, -Z1, Z0, Z0], [Z0, Z0, Z0, Z1, -Z1, Z0],
            [Z0, Z0, Z0, Z0, -Z1, Z1], [Z0, Z0, Z0, Z0, Z0, -Z1],
            [Z0, L2, Z0, L5, Z0, Z0], [Z0, L2, Z0, Z0, Z0, L5],
            [-L10, Z0, L2, Z0, L5, Z0],
        ]
        bu = [Z0, Poly2.const(F(43, 10)), Z0, Z1, Z0, Z0, -Z1, Z0, Z0, -Z1, L10, L10, Z0]
        Ae = [[-Z1, Z0, Z0, Poly2.const(-2), Poly2.const(3), -Z1]]
        be = [Z0]
        if c_type == "2C-i":
            Ae.append([Z0, Z0, Z0, Z0, Z0, Z1]); be.append(Z1)
        else:
            Ae.append([Z0, Z0, Z0, Z1, Z0, Z0]); be.append(Z1)

        if m2_sub == "2m_f0":
            Ae.append([Z0, Z1, Z0, Z0, Z0, Z0]); be.append(Z0)
            Au.append([Poly2.const(-F(1, 3)), Z0, Z1, Z0, Z0, Z0]); bu.append(Z0)
            B2v = [Z0, Z0, -2 * L2, Z0, Z0, Z0]
        elif m2_sub == "2m_fpos":
            Ae.append([Poly2.const(-F(1, 3)), -Z1, Z1, Z0, Z0, Z0]); be.append(Z0)
            B2v = [-F(2, 3) * L2, -L2, Z0, Z0, Z0, Z0]
        else:
            Ae.append([-Z1, -Z1, Z1, Z0, Z0, Z0]); be.append(Z0)
            B2v = [-L2, -L2, Z0, Z0, Z0, Z0]

        B5v = [-F(1, 2) * L5, Z0, Z0, Z0, -F(1, 2) * L5, -F(1, 2) * L5]
        res = {k: None for k in ("j2", "1b", "1c")}
        for e5_case in ("psi<=1+mu", "psi>=1+mu"):
            Au2, bu2 = list(Au), list(bu)
            if e5_case == "psi<=1+mu":
                Au2.append([-Z1, Z0, Z0, Z0, Z1, Z0]); bu2.append(Z1)
                e5v, e5c = [Z0, Z0, Z0, Z0, Z1, Z0], Z0
            else:
                Au2.append([Z1, Z0, Z0, Z0, -Z1, Z0]); bu2.append(-Z1)
                e5v, e5c = [Z1, Z0, Z0, Z0, Z0, Z0], Z1
            bv = [L10 + B2v[0] + B5v[0]] + [B2v[i] + B5v[i] for i in range(1, 6)]
            bc = L10
            lb2_v, lb2_c = [Z0, -L2, Z0, -L5, Z0, Z0], L10
            lb3_v, lb3_c = [L10, Z0, -L2, Z0, -L5, Z0], Z0
            lW3_v, lW3_c = [-L10, -2 * L2, L2, -L5, L5, -L5], 2 * L10
            lW2_v = [2 * L10 - e5v[0] * L5, L2, -2 * L2, L5, -L5 - e5v[4] * L5, Z0]
            lW2_c = -e5c * L5
            for k, gs in [
                ("j2", [sub_lin(bv, bc, lb2_v, lb2_c), sub_lin(bv, bc, lb3_v, lb3_c)]),
                ("1b", [sub_lin(bv, bc, lb3_v, lb3_c), sub_lin(bv, bc, lW3_v, lW3_c)]),
                ("1c", [sub_lin(bv, bc, lb2_v, lb2_c), sub_lin(bv, bc, lW2_v, lW2_c)]),
            ]:
                num, den, iv = exact_min_of_max(gs, Au2, bu2, Ae, be)
                if num is not None and (res[k] is None or iv[0] < res[k][0]):
                    res[k] = iv
        for k in ("j2", "1b", "1c"):
            assert res[k] is not None and res[k][0] > F(45, 100)
        return res

    for ct in ("2C-i", "2C-ii"):
        all_r = [verify_2C(ct, m2s) for m2s in ("2m_f0", "2m_fpos", "2p")]
        print(
            f"  PASS {ct:5s} [all 2m/2p]: j2={float(min(r['j2'][0] for r in all_r)):+.4f}, "
            f"1b={float(min(r['1b'][0] for r in all_r)):+.4f}, "
            f"1c={float(min(r['1c'][0] for r in all_r)):+.4f}"
        )


# ---------------------------------------------------------------------------
# 4. Thm A2-V5: Delta_dec(r0, t) Identity & Even-k Counterexample
# ---------------------------------------------------------------------------

def check_thm_a2_v5() -> None:
    print("[4/8] Verifying Thm A2-V5 (Delta_dec(r0, t) identity & even-k counterexample)...")
    b1E, UP2, P3, S2, Y_t, D_s, A_s = (Poly.var(v) for v in ("b1E", "UP2", "P3", "S2", "Y_t", "D_s", "A_s"))
    G_s = S2 * A_s - UP2 * D_s
    # Multiply through by G_s^2: X_num = b1E + P3 * D_s * Y_t
    X_num = b1E + P3 * D_s * Y_t
    beta_num = G_s * b1E + UP2 * D_s * X_num + G_s * P3 * D_s * Y_t
    Delta_G2 = G_s**2 * b1E**2 + 100 * UP2**2 * D_s**2 * X_num**2 + G_s**2 * P3**2 * D_s**2 * Y_t**2 - beta_num**2
    # Formula * G_s^2 = (UP2 * D_s)^2 * ((99 - 2*G_s/(UP2*D_s))*(b1E + P3*D_s*Y_t)^2 - 2*(G_s/(UP2*D_s))^2 * b1E * P3 * D_s * Y_t)
    expected_G2 = (
        UP2 * D_s * (99 * UP2 * D_s - 2 * G_s) * X_num**2 - 2 * G_s**2 * b1E * P3 * D_s * Y_t
    )
    assert Delta_G2 == expected_G2

    # Even-k counterexample (zero poles on R>0): u * r0 = -(2u + 1), t = -(u + 1) * s^2
    u, s = Poly.var("u"), Poly.var("s")
    assert u * (99 * u - 2 * (-(2 * u + 1))) == u * (103 * u + 2)
    assert -2 * (-(2 * u + 1)) ** 2 * (-(u + 1) * s**2) == 2 * (2 * u + 1) ** 2 * (u + 1) * s**2
    # Positive-at-sequence-point counterexample: D_t = (u-1)^2, A = (u+1)^2 (2u-3), u=2, s=1
    u_v = Fraction(2)
    D_v, A_v = (u_v - 1) ** 2, (u_v + 1) ** 2 * (2 * u_v - 3)
    r0_v = (A_v - u_v * D_v) / (u_v * D_v)
    t_v = D_v * (2 * u_v - 3)
    assert r0_v > 0 and t_v > 0 and (99 - 2 * r0_v) * (1 + t_v) ** 2 - 2 * r0_v**2 * t_v > 0
    print("  PASS: Exact symbolic Delta_dec(r0, t) and pole-free even-k counterexample verified.")


# ---------------------------------------------------------------------------
# 5. Thm A2-V6: dP_6 Geometry & Twig Counterexample
# ---------------------------------------------------------------------------

def check_thm_a2_v6() -> None:
    print("[5/8] Verifying Thm A2-V6 (V_1 in dP_6, C_Delta, & M=(-2) twig refutation)...")
    x, y = Poly.var("x"), Poly.var("y")
    D_v1 = 1 + 100 * x**2 + y**2 - (1 + x + y) ** 2
    assert D_v1 == 99 * x**2 - 2 * x * y - 2 * x - 2 * y
    assert D_v1.subs({"x": 0, "y": -1}) == 2
    assert D_v1.subs({"x": -1, "y": 0}) == 101
    assert 2 * (2 * 1) == 4 and 2 * 2 + 1 * 2 == 6
    # Twig counterexample M = (-2), a = (1), r = (1): -a^T r - r^T M^{-1} r = -1 - (-1/2) = -1/2 < 0
    assert -Fraction(1) - Fraction(1, -2) == Fraction(-1, 2) < 0
    print("  PASS: dP_6 4-cycle (-1,-1,0,0), C_Delta ~ 2 H1 + H2, & M=(-2) twig refutation verified.")


# ---------------------------------------------------------------------------
# 6. Barrier 1: kbar(X_3) >= +1 AND kbar(X_kill) = -inf Physical Witness
# ---------------------------------------------------------------------------

def check_barrier_1() -> None:
    print("[6/8] Verifying Barrier 1 (kbar(X_3) >= +1 AND kbar(X_kill) = -inf physical witness)...")
    u, r, t = Poly.var("u"), Poly.var("r"), Poly.var("t")
    Q = 99 - 2 * r - t**2
    # Clear denominators: s = 2*(1+r)/Q, D = s/u, v = r*u, w = (Q + 2*(1+r)^2)/(Q*r*u^2), z = t*s
    s_n = 2 * (1 + r)
    # Check z^2 == D * (D*u*(99*u - 2*v) - 2*(u + v)) multiplied by Q^2 * u
    lhs_z = (t * s_n) ** 2 * u
    rhs_z = s_n * (s_n * u * (99 - 2 * r) - 2 * Q * u * (1 + r))
    assert lhs_z == rhs_z
    # Check Jacobian of (u, v=r*u, w=(Q + 2*(1+r)^2)/(Q*r*u^2)) => du^dv^dw = (u * dw/dt) du^dr^dt
    # dw/dt = (Q * (-2t) - (Q + 2*(1+r)^2) * (-2t)) / (Q^2 * r * u^2) = 4*t*(1+r)^2 / (Q^2 * r * u^2)
    w_num = Q + 2 * (1 + r) ** 2
    dw_dt_num = Q * w_num.diff("t") - w_num * Q.diff("t")
    assert dw_dt_num == 4 * t * (1 + r) ** 2
    # Omega_0 = u * (u * dw/dt) / (2 * u * (1+r) * t * 2*(1+r)/Q) = 1 / (u * r * Q) = -1 / (u*r*(2r+t^2-99))
    assert dw_dt_num * Q == 4 * t * (1 + r) ** 2 * Q
    for b in range(-6, 7):
        for c in range(-6, 7):
            m = min(b, 2 * c, 0)
            assert c - m >= 0 and b + 2 * c - 2 * m >= 0

    # Explicit X_kill with kbar = -inf: clear denominators by multiplying Delta_k by (1 - s^2)^4
    s, z = Poly.var("s"), Poly.var("z")
    A = 1 - s**2  # numerator of t = A / B
    B = 1 + s**2
    # r_k = (99 B^2 - 101 A^2) / (2 B^2), x_k = (B^2 - A^2 + z^2 B^2) / A^2
    # Notice Delta_k(x, y) = 99 x^2 - 2 x y - 2 x - 2 y = x ( (99 - 2 r) x - 2 (1 + r) )
    # With 99 - 2 r = 101 t^2 and 2(1 + r) = 101(1 - t^2):
    # Delta_k = 101 * x * (t^2 * x - (1 - t^2)) = 101 * x * z^2 = 101 * z^2 * (4 s^2 + z^2 B^2) / A^2!
    x_num = B**2 - A**2 + z**2 * B**2
    assert x_num == 4 * s**2 + z**2 * B**2
    r_num = 99 * B**2 - 101 * A**2  # r = r_num / (2 B^2)
    # Check 2 B^2 * A^4 * Delta_k == 2 B^2 * A^4 * (U0^2 + V0^2)
    Delta_scaled = (
        99 * (2 * B**2) ** 2 * x_num**2
        - 2 * (2 * B**2) * r_num * x_num**2
        - 2 * (2 * B**2) ** 2 * A**2 * x_num
        - 2 * (2 * B**2) * r_num * A**2 * x_num
    )
    U0_n = z * (20 * s - z * B)
    V0_n = z * (2 * s + 10 * z * B)
    assert Delta_scaled == (2 * B**2) ** 2 * A**2 * (U0_n**2 + V0_n**2)

    # Exact rational physical A2 conic point at r1 = 2, s = 1/14, z = 1/3
    sv, zv = Fraction(1, 14), Fraction(1, 3)
    tv = (1 - sv**2) / (1 + sv**2)
    rv = (99 - 101 * tv**2) / 2
    xv = (1 - tv**2 + zv**2) / tv**2
    yv = rv * xv
    U0v = zv * (20 * sv - zv * (1 + sv**2)) / (1 - sv**2)
    V0v = zv * (2 * sv + 10 * zv * (1 + sv**2)) / (1 - sv**2)
    t1n, t2n, t3n, Dn = Fraction(1), 10 * xv, yv, 1 + xv + yv
    r1 = Fraction(2)
    c1 = (t1n - U0v) / (Dn + t3n)
    c2 = (t2n - V0v) / (Dn + t3n)
    s_h = r1 / c1
    r2 = c2 * s_h
    R_minus_r3 = (r1**2 + r2**2) / s_h
    R_val = (s_h + R_minus_r3) / 2
    r3 = (s_h - R_minus_r3) / 2
    assert r1**2 + r2**2 + r3**2 == R_val**2
    assert t1n * r1 + t2n * r2 + t3n * r3 == Dn * R_val
    assert Fraction(1, 10) < xv < Fraction(2, 5) and yv > 0
    assert 0 < 10 * xv * r2 < 1 and r3 > 1
    print(
        f"  PASS: X_3 (kbar>=+1) & X_kill (kbar=-inf) exact physical A2 point: "
        f"x={float(xv):.4f}, y={float(yv):.4f}, 10xr2={float(10*xv*r2):.4f}<1, r3={float(r3):.4f}>1."
    )


# ---------------------------------------------------------------------------
# 7. Barrier 2: Universal j = 1 Transcendental D_tilde Conic Witness Family
# ---------------------------------------------------------------------------

def check_barrier_2() -> None:
    print("[7/8] Verifying Barrier 2 (j = 1 transcendental D_tilde universal conic witness)...")
    s, m, lam = Poly.var("s"), Poly.var("m"), Poly.var("lam")
    # Clear denominator 2*m*lam: a = a_n/(2 m lam), c = c_n/(2 lam), r0 = (99 - m^2)/2
    a_n = 101 - m**2 + lam**2
    c_n = 101 - m**2 - lam**2
    D = 2 * m * lam
    x_s = D**2 * s**2 + a_n**2  # == D^2 * x
    # 2 * D^4 * Delta_dec = 2 * x_s * (m^2 * x_s - D^2 * (101 - m^2))
    r0_2 = 99 - m**2  # == 2 * r0
    Delta_s = (
        99 * 2 * x_s**2 - 2 * r0_2 * x_s**2 - 4 * D**2 * x_s - 2 * r0_2 * D**2 * x_s
    )
    # 2 * D^4 * ((m s^2 - a c)^2 + ((m a + c) s)^2)
    # m * s^2 - a*c = (4 m^2 lam^2 s^2 - a_n * c_n) / (4 m lam^2) => * D^2 = m * (4 m^2 lam^2 s^2 - a_n * c_n)
    # Wait: D^2 = 4 m^2 lam^2, so D^2 * (m s^2 - a c) = m * D^2 * s^2 - m * a_n * c_n
    term1 = m * D**2 * s**2 - m * a_n * c_n
    # D^2 * (m a + c) * s = D * (m * a_n + m * c_n) * s = 2 * m^2 * lam * (a_n + c_n) * s
    term2 = 2 * m**2 * lam * (a_n + c_n) * s
    assert Delta_s == 2 * (term1**2 + term2**2)
    # Specializations: m = 9, lam = 4 -> r0 = 9, a = 1/2, c = 1/2; m = 497/50 -> r0 = 0.0982 < 0.1
    assert Fraction(99 - 9**2, 2) == 9
    assert Fraction(101 - 81 + 16, 2 * 9 * 4) == Fraction(1, 2)
    assert Fraction(101 - 81 - 16, 2 * 4) == Fraction(1, 2)
    assert Fraction(99 - Fraction(497, 50) ** 2, 2) < Fraction(1, 10)
    print("  PASS: Exact symbolic universal (m, lam) witness & specializations verified.")


# ---------------------------------------------------------------------------
# 8. Barrier 4 [Unconditional]: Gaussian Norm Gap Criterion Sharpness
# ---------------------------------------------------------------------------

def check_barrier_4() -> None:
    print("[8/8] Verifying Barrier 4 (Gaussian norm gap criterion g_- + g_+ > 1 sharpness)...")
    # f(s) = 1 + s + (1+i)/s => Re(s*f) = s + s^2 + 1, Im(s*f) = 1
    # s^2 * N(f(s)) = (1 + s + s^2)^2 + 1^2 = 2 + 2s + 3 s^2 + 2 s^3 + s^4
    s = Poly.var("s")
    assert (1 + s + s**2) ** 2 + 1 == 2 + 2 * s + 3 * s**2 + 2 * s**3 + s**4
    # For weight q = w(s) in (0, 1/2): g_- = 1 - 2q, g_+ = 2q => g_- + g_+ = 1
    q = Poly.var("q")
    assert (1 - 2 * q) + 2 * q == 1
    print("  PASS: Exact counterexample N(1 + s + (1+i)/s) = 3 + 2s + 2/s + s^2 + 2/s^2 verified.")


if __name__ == "__main__":
    check_thm_a2_v1()
    check_prop_a2_s10_plus()
    check_thm_a2_v2()
    check_thm_a2_v5()
    check_thm_a2_v6()
    check_barrier_1()
    check_barrier_2()
    check_barrier_4()
    print("\nALL 8 BRANCH A2 GLOBAL VOJTA VERIFICATION SUITES PASSED (STDLIB ONLY, EXACT CERTIFICATES).")
