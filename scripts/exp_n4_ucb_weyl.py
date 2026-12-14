#!/usr/bin/env python3
r"""Experiment N4 of the paper "Chernoff approximations on UC_b: an impossibility theorem for
finite-reading schemes and an exponential rate for a model class of coefficients",
Section "Numerical experiments", subsection "Experiment N4: the UC_b theorem and the Weyl variant".

Setting.  L = a(x) d^2 with a = a0 + eps cos x, b = c = 0, a0 = 1.  Operators of the form
sum_k e^{ikx} m_k(D) are fibred over theta in {0, 1/4, 1/2, 3/4}, which is the same as working on
the 8 pi-periodic line.  The UC_b norm is computed as sup_x int |K(x,y)| dy from the periodised
kernel rebuilt from the fibre matrices (Gaussian tails beyond half a period are of order e^{-30});
the L^2 norm is the supremum over fibres of the spectral norm.
One-step operators (step h):
  left   Op_L(exp(-h a(x) xi^2))                     (frozen Gaussian, frozen at x)
  weyl   Op_W(exp(-h a(x) xi^2))                     (plain midpoint kernel R^W)
  weylc  Op_W(exp(h sigma)), sigma = -a xi^2 - i a' xi + a''/4, the Weyl symbol of a d^2
         (the Weyl-corrected step R^sharp of the paper)
References e^{hL} and e^{hL^W}, L^W = a d^2 + a' d + a''/4.  Chernoff function of growing order
S(tau) = sum_{j<=m} c_j^{(m)} R(tau/j)^j (Richardson weights in 1/j), products in mpmath (40 digits,
window |n| <= 10 per fibre); one-step quantities in float64.

What is printed (computed value next to the value reported in the paper):
  U1  resolvent kernel L^1 norm, Dunford constant c_phi = 3.9807, branch L^1 kernels of the
      continuous Dyson terms versus their bound.
  U2  strip lemma (discrete and continuous branch multipliers at complex zeta_0).
  U3  complex circle lemma (exact Richardson branch error, mpmath).
  U4  C_1 = max_{|z|<=3.24} |z/(e^z-1)| (paper: numerical value 3.373, analytical bound 8.196).
  U5  ||T_{N,j}(tau)||_{UC_b}, N <= 4, j <= 32: uniform in j and at most 2.3% of the bound of the
      Dyson proposition in UC_b.
  U6  table of UC_b errors ||S(1/n)^n - e^L|| (left, R^sharp, plain Weyl; m = n), the cube-root
      depth rule m = ceil(2 tau^{-1/3}), plain Weyl against e^{tL^W}, ratio UC_b/L^2
      (paper: [0.98, 2.42]) and ||S^n||_{UC_b} (paper: <= 1.002 for left and R^sharp).
  U7  one-step exponents in h at eps = 0.3 (paper: 0.497 left, 0.494 R^W vs e^{hL},
      0.988 R^W vs e^{hL^W}, 1.012 R^sharp vs e^{hL}) and the ratio to the constant of the
      sqrt(h) theorem at h = 0.00625 (paper: 0.999).
  U8  global error ||R(tau/j)^j - e^{tau L}||_{UC_b} ~ C/j at tau = 0.5.
  U9  first variation of the corrected Weyl step is O(h).

Usage:
  python3 exp_n4_ucb_weyl.py          default mode: U1-U5, U7-U9 in full; U6 for n <= 8 (left,
                                      R^sharp, plain Weyl) and n = 4, 16 (cube-root rule);
                                      about 1-2 minutes
  python3 exp_n4_ucb_weyl.py --full   U6 for every n of the paper table (n <= 12, cube-root
                                      rule up to n = 32); uses 4 worker processes, about 1 minute on 4 cores
Exit status 0 iff all checks pass.
"""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
import sys
import time
import random
import cmath
from fractions import Fraction
from math import factorial, comb, e as E_, pi, sqrt, cos, sin, exp, ceil

import numpy as np
import mpmath as mp
import scipy.linalg as sl
from scipy.special import exp1
from scipy.integrate import quad

FULL = "--full" in sys.argv
T0 = time.time()
random.seed(134)
CHECKS = []


def check(name, ok, **info):
    CHECKS.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: " + ", ".join(f"{k}={v}" for k, v in info.items()),
          flush=True)


def elapsed():
    print(f"  (elapsed {time.time() - T0:.1f} s)", flush=True)


def cw(m):
    return [Fraction((-1) ** (m - j) * j ** m, factorial(j) * factorial(m - j)) for j in range(1, m + 1)]


def run_jobs(fn, jobs):
    if FULL:
        from multiprocessing import Pool
        with Pool(4) as pool:
            return pool.map(fn, jobs, chunksize=1)
    return [fn(a) for a in jobs]


# ======================================================================= analytic helpers
def l1_of_inverse_ft(vals, dxi):
    """||m^vee||_{L^1(R)} for samples m(xi_k) on a uniform grid (FFT)."""
    Nn = len(vals)
    ker = np.fft.fft(vals) * dxi / (2 * pi)
    dx = 2 * pi / (Nn * dxi)
    return float(np.abs(ker).sum() * dx)


def dd_contour(lams, tau, Q=256):
    """int_{s_0+..+s_N = tau} prod e^{lam_r s_r} ds (divided difference of e^{tau z}); lams: [npts, N+1]."""
    c = lams.mean(axis=1, keepdims=True)
    R = np.abs(lams - c).max(axis=1, keepdims=True) + 1.0
    th = 2 * pi * np.arange(Q) / Q
    z = c + R * np.exp(1j * th)[None, :]
    val = np.exp(tau * z) * (z - c)
    for r in range(lams.shape[1]):
        val = val / (z - lams[:, r:r + 1])
    return val.mean(axis=1)


def branches(N):
    """all (p, eta, weight): p a composition of N, |eta_r| <= p_r, eta_r = p_r mod 2."""
    out = []

    def comps(n):
        if n == 0:
            yield []
            return
        for f in range(1, n + 1):
            for rest in comps(n - f):
                yield [f] + rest
    for p in comps(N):
        lists = [[(e, comb(pr, (pr - e) // 2) / 2 ** pr) for e in range(-pr, pr + 1, 2)] for pr in p]

        def rec(i, eta, w):
            if i == len(p):
                out.append((p, list(eta), w))
                return
            for e, ww in lists[i]:
                rec(i + 1, eta + [e], w * ww)
        rec(0, [], 1.0)
    return out


def hsum_np(ws, M):
    if M < 0:
        return 0j
    cur = [ws[0] ** i for i in range(M + 1)]
    for w in ws[1:]:
        new, acc = [], 0j
        for i in range(M + 1):
            acc = acc * w + cur[i]
            new.append(acc)
        cur = new
    return cur[M]


def Fdisc(mu, N, j, lib=np):
    k = len(mu) - 1
    if j < k:
        return 0
    if lib is np:
        u = 1.0 / j
        ws = [cmath.exp(u * x) for x in mu]
        return u ** N * cmath.exp(u * sum(mu[:k])) * hsum_np(ws, j - k)
    u = mp.mpf(1) / j
    ws = [mp.e ** (u * x) for x in mu]
    cur = [ws[0] ** i for i in range(j - k + 1)]
    for w in ws[1:]:
        new, acc = [], mp.mpc(0)
        for i in range(j - k + 1):
            acc = acc * w + cur[i]
            new.append(acc)
        cur = new
    return u ** N * mp.e ** (u * sum(mu[:k])) * cur[j - k]


# ======================================================================= fibre machinery (float64)
def sym_coeffs(base, h, a0, eps, xis, kmax, NX=512):
    """b_k(xi) = (2pi)^{-1} int e^{h sigma(x, xi)} e^{-ikx} dx, k = -kmax..kmax (FFT in x)."""
    x = 2 * pi * np.arange(NX) / NX
    X, XI = np.meshgrid(x, xis, indexing="ij")
    a = a0 + eps * np.cos(X)
    if base in ("left", "weyl"):
        s = -a * XI ** 2
    else:
        s = -a * XI ** 2 + 1j * eps * np.sin(X) * XI - eps * np.cos(X) / 4   # a' = -eps sin, a'' = -eps cos
    F = np.fft.fft(np.exp(h * s), axis=0) / NX
    ks = np.arange(-kmax, kmax + 1)
    return ks, F[ks % NX, :]


def R_mat(base, h, a0, eps, theta, K):
    """fibre matrix of one step, modes theta + n, |n| <= K; column = input."""
    xi = theta + np.arange(-K, K + 1)
    Gd = 2 * K + 1
    kmax = min(2 * K, 200)
    M = np.zeros((Gd, Gd), complex)
    if base == "left":
        ks, B = sym_coeffs(base, h, a0, eps, xi, kmax)
        for i, k in enumerate(ks):
            if k >= 0:
                M[k:, :Gd - k] += np.diag(B[i, :Gd - k])
            else:
                M[:Gd + k, -k:] += np.diag(B[i, -k:])
    else:   # input xi_c, output xi_r = xi_c + k, symbol evaluated at the midpoint theta + (n_c + n_r)/2
        half = theta + np.arange(-2 * K, 2 * K + 1) / 2.0       # all midpoints
        ks, B = sym_coeffs(base, h, a0, eps, half, kmax)
        r, c = np.meshgrid(np.arange(Gd), np.arange(Gd), indexing="ij")
        k = r - c
        mask = np.abs(k) <= kmax
        M[mask] = B[(k + kmax)[mask], (r + c)[mask]]
    return M


def L_mat(a0, eps, theta, K, weyl=False):
    xi = theta + np.arange(-K, K + 1)
    Gd = 2 * K + 1
    L = np.diag(-a0 * xi ** 2).astype(complex)
    for c in range(Gd):
        up = -eps / 2 * xi[c] ** 2 + (-eps / 2 * (xi[c] + 0.25) if weyl else 0)
        dn = -eps / 2 * xi[c] ** 2 + (-eps / 2 * (-xi[c] + 0.25) if weyl else 0)
        if c + 1 < Gd:
            L[c + 1, c] = up
        if c - 1 >= 0:
            L[c - 1, c] = dn
    return L


def ucb_norm(mats, thetas, K, P, NXg=48):
    """sup_x int |K_P(x,y)| dy of the operator with fibre matrices mats[i] (theta = thetas[i])."""
    n = np.arange(-K, K + 1)
    dy = min(0.02, pi / (6 * (K + 1.0)))
    Ny = int(ceil(2 * pi * P / dy))
    ys = -pi * P + 2 * pi * P * np.arange(Ny) / Ny
    dy = 2 * pi * P / Ny
    Ey = [np.exp(-1j * np.outer(th + n, ys)) for th in thetas]

    def rows(xs):
        Ksum = 0
        for th, M, E in zip(thetas, mats, Ey):
            Ksum = Ksum + np.exp(1j * np.outer(xs, th + n)) @ M @ E
        return np.abs(Ksum).sum(axis=1) * dy / (2 * pi * P)

    xs = 2 * pi * np.arange(NXg) / NXg
    r = rows(xs)
    best = float(r.max())
    x0, w = xs[int(r.argmax())], 2 * pi / NXg
    for _ in range(3):
        xs2 = x0 + np.linspace(-w, w, 9)
        r2 = rows(xs2)
        best = max(best, float(r2.max()))
        x0, w = xs2[int(r2.argmax())], w / 4
    return best


def l2_norm(mats):
    return max(float(np.linalg.norm(M, 2)) for M in mats)


def h1_job(args):
    """one-step errors ||R(h) - e^{hL}|| (or e^{hL^W}) in L^2 and UC_b."""
    base, ref, h, a0, eps = args
    K = int(ceil(12 / sqrt(h))) + 4
    mats = {}
    for th in [0.0, 0.125, 0.25, 0.375, 0.5]:
        mats[th] = R_mat(base, h, a0, eps, th, K) - sl.expm(h * L_mat(a0, eps, th, K, weyl=(ref == "LW")))
    return dict(base=base, ref=ref, h=h, eps=eps, l2=l2_norm(list(mats.values())),
                ucb=ucb_norm([mats[0.0]], [0.0], K, 1))


def h3_job(args):
    base, tau, j, a0, eps = args
    K, P = 30, 4
    th = [q / P for q in range(P)]
    mats = [np.linalg.matrix_power(R_mat(base, tau / j, a0, eps, t_, K), j)
            - sl.expm(tau * L_mat(a0, eps, t_, K)) for t_ in th]
    return dict(base=base, j=j, ucb=ucb_norm(mats, th, K, P))


def h4_job(args):
    """UC_b and L^2 norms of the eps^N coefficients T_{N,j}(tau) of R_eps(tau/j)^j."""
    a0, tau, j, Nmax, K, P = args
    th = [q / P for q in range(P)]
    out = {N: [] for N in range(1, Nmax + 1)}
    Gd = 2 * K + 1
    h = tau / j
    for t_ in th:
        xi = t_ + np.arange(-K, K + 1)
        D = []
        for p in range(Nmax + 1):
            M = np.zeros((Gd, Gd))
            col = (-h) ** p / factorial(p) * xi ** (2 * p) * np.exp(-h * a0 * xi ** 2)
            for q in range(p + 1):
                s = p - 2 * q
                w = comb(p, q) / 2.0 ** p
                if s >= 0:
                    M[s:, :Gd - s] += np.diag(w * col[:Gd - s])
                else:
                    M[:Gd + s, -s:] += np.diag(w * col[-s:])
            D.append(M)

        def smul(X, Y):
            Z = [np.zeros_like(X[0]) for _ in range(Nmax + 1)]
            for a in range(Nmax + 1):
                for b in range(Nmax + 1 - a):
                    Z[a + b] += X[a] @ Y[b]
            return Z
        Pw = [np.eye(Gd)] + [np.zeros((Gd, Gd)) for _ in range(Nmax)]
        B, e = D, j
        while e:
            if e & 1:
                Pw = smul(Pw, B)
            e >>= 1
            if e:
                B = smul(B, B)
        for N in range(1, Nmax + 1):
            out[N].append(Pw[N])
    return dict(a0=a0, tau=tau, j=j, ucb={N: ucb_norm(out[N], th, K, P) for N in out})


# ======================================================================= rates (mpmath)
def h2_job(args):
    base, rule, n, theta, a0, eps, t, K, dps, refs = args
    mp.mp.dps = dps
    tau = mp.mpf(t) / n
    m = max(1, int(np.ceil(2.0 * float(tau) ** (-1.0 / 3)))) if rule == "p13" else n
    Gd = 2 * K + 1
    xi = [mp.mpf(theta) + k for k in range(-K, K + 1)]
    A0, EP = mp.mpf(a0), mp.mpf(eps)

    def entry(h, xin, k):
        if base == "left":
            z = h * EP * xin ** 2
            return mp.e ** (-h * A0 * xin ** 2) * (-1) ** abs(k) * mp.besseli(abs(k), z)
        xm = xin + mp.mpf(k) / 2
        if base == "weyl":
            z = h * EP * xm ** 2
            return mp.e ** (-h * A0 * xm ** 2) * (-1) ** abs(k) * mp.besseli(abs(k), z)
        # weylc: exact series for the Fourier coefficients of the corrected Weyl symbol
        A = (xm - mp.mpf(1) / 2) ** 2
        B = (xm + mp.mpf(1) / 2) ** 2
        kk = abs(k)
        c = h * EP / 2
        tot, l = mp.mpf(0), 0
        while True:
            if k >= 0:
                term = c ** (2 * l + kk) * A ** (l + kk) * (B ** l if l else 1) / (mp.factorial(l) * mp.factorial(l + kk))
            else:
                term = c ** (2 * l + kk) * (A ** l if l else 1) * B ** (l + kk) / (mp.factorial(l) * mp.factorial(l + kk))
            tot += term
            l += 1
            if l > 4 and abs(term) < mp.mpf(10) ** (-dps - 5) * (abs(tot) + mp.mpf(10) ** (-dps * 2)):
                break
            if l > 400:
                break
        return mp.e ** (-h * A0 * xm ** 2) * (-1) ** kk * tot

    def Rmat(h):
        M = np.array([[mp.mpf(0)] * Gd for _ in range(Gd)], dtype=object)
        for c in range(Gd):
            for r in range(Gd):
                M[r, c] = entry(h, xi[c], r - c)
        return M

    def mpow(X, e):
        P_, B_ = None, X
        while e:
            if e & 1:
                P_ = B_ if P_ is None else np.dot(P_, B_)
            e >>= 1
            if e:
                B_ = np.dot(B_, B_)
        return P_

    S = np.array([[mp.mpf(0)] * Gd for _ in range(Gd)], dtype=object)
    for j, c in enumerate(cw(m), start=1):
        S = S + mp.mpf(c.numerator) / c.denominator * mpow(Rmat(tau / j), j)
    Sn = mpow(S, n)
    out = dict(base=base, rule=rule, n=n, theta=theta, m=m, eps=eps, Sn=np.array(Sn, dtype=float))
    for ref in refs:
        L = mp.matrix(Gd, Gd)
        for c in range(Gd):
            L[c, c] = -A0 * xi[c] ** 2 * t
            up = -EP / 2 * xi[c] ** 2 + (-EP / 2 * (xi[c] + mp.mpf(1) / 4) if ref == "LW" else 0)
            dn = -EP / 2 * xi[c] ** 2 + (-EP / 2 * (-xi[c] + mp.mpf(1) / 4) if ref == "LW" else 0)
            if c + 1 < Gd:
                L[c + 1, c] = up * t
            if c - 1 >= 0:
                L[c - 1, c] = dn * t
        E = mp.expm(L)
        out["D_" + ref] = np.array([[float(Sn[r, c] - E[r, c]) for c in range(Gd)] for r in range(Gd)])
    return out


# values reported in Experiment N4 (UC_b errors, a0 = t = 1)
PAPER = {
    ("left", "p1", 0.3): {2: 1.2e-2, 4: 5.7e-5, 8: 4.8e-10, 12: 1.6e-15},
    ("left", "p1", 0.1): {4: 3.1e-6, 8: 1.8e-12, 12: 4.9e-19},
    ("weylc", "p1", 0.3): {2: 5.4e-3, 4: 3.0e-6, 8: 3.1e-12, 12: 7.1e-17},
    ("weylc", "p1", 0.1): {4: 6.9e-7, 8: 1.5e-14, 12: 1.0e-21},
    ("weyl", "p1", 0.3): {2: 0.124, 4: 0.122, 8: 0.122},
    ("left", "p13", 0.3): {4: 5.7e-5, 16: 1.1e-9, 32: 6.2e-13},
}
PAPER_WEYL_LW = {2: 3.6e-3, 4: 2.5e-6, 8: 8.2e-13}
NAMES = {"left": "left", "weylc": "R^sharp", "weyl": "plain Weyl"}


def agrees(x, ref):
    """agreement with a value printed to 2 or 3 significant digits (relative tolerance 6%)."""
    return abs(x / ref - 1) <= 0.06


def main():
    print(f"Experiment N4 (UC_b theorem and Weyl variant), mode = {'full' if FULL else 'default'}")
    # ================================================================ U1
    a0 = 1.0
    worst = 0.0
    for lam in [1.0, 2.0 * cmath.exp(1j * 1.2), 0.3 * cmath.exp(-1j * 2.0), 5 * cmath.exp(1j * 2.05)]:
        sq = cmath.sqrt(lam / a0)
        num = 2 * quad(lambda y: abs(cmath.exp(-sq * y) / (2 * cmath.sqrt(a0 * lam))), 0, np.inf, limit=200)[0]
        exact = 1 / (abs(lam) * cos(cmath.phase(lam) / 2))
        worst = max(worst, abs(num / exact - 1))
        for xi in (0.0, 0.7, 2.5):
            re = 2 * quad(lambda y: (cmath.exp(-sq * y) / (2 * cmath.sqrt(a0 * lam)) * cos(xi * y)).real,
                          0, np.inf, limit=200)[0]
            im = 2 * quad(lambda y: (cmath.exp(-sq * y) / (2 * cmath.sqrt(a0 * lam)) * cos(xi * y)).imag,
                          0, np.inf, limit=200)[0]
            worst = max(worst, abs(complex(re, im) * (lam + a0 * xi ** 2) - 1))
    phi = 2 * pi / 3
    c_phi = (exp1(-cos(phi)) + phi * E_) / (pi * cos(phi / 2))
    ratio_max = 0.0
    for a0_ in (0.5, 1.0):
        q_phi = (1 + 1 / cos(phi / 2)) / a0_
        for tau in (0.1, 1.0):
            Nn = 2 ** 12
            L_ = sqrt(60.0 / (tau * a0_)) + 6
            xi = -L_ + 2 * L_ * np.arange(Nn) / Nn
            dxi = 2 * L_ / Nn
            for N in (1, 2, 3):
                for eta in np.array(np.meshgrid(*[[-1, 1]] * N)).T.reshape(-1, N):
                    path = np.concatenate([[0], np.cumsum(eta)])
                    xis = xi[:, None] + path[None, :]
                    Mc = 2.0 ** (-N) * np.prod(-xis[:, :-1] ** 2, axis=1) * dd_contour(-a0_ * xis ** 2, tau)
                    ratio_max = max(ratio_max, l1_of_inverse_ft(Mc, dxi) / (2.0 ** (-N) * c_phi * q_phi ** N))
    check("U1 resolvent kernel and Dunford constant", worst < 1e-6 and ratio_max <= 1 and abs(c_phi - 3.9807) < 1e-3,
          max_rel_err_kernel=f"{worst:.1e}", c_phi=round(c_phi, 4), max_branch_L1_over_bound=f"{ratio_max:.3f}")

    # ================================================================ U2 strip lemma
    worstD = worstC = 0.0
    allbr = {N: branches(N) for N in (1, 2, 3, 4)}
    for trial in range(400):
        a0_ = random.choice([0.5, 1.0, 2.0])
        tau = random.choice([0.01, 0.1, 0.5])
        N = random.randint(1, 4)
        p, eta, w = random.choice(allbr[N])
        k = len(p)
        rho = random.choice([0.05, 0.3, 0.5, 1.0])
        v = rho * random.uniform(-1, 1)
        x = random.choice([random.uniform(-1, 1), random.uniform(-4, 4) / sqrt(a0_)])
        z = complex(x, v)
        S = np.concatenate([[0], np.cumsum(eta)]) * sqrt(tau)
        zet = [z + s for s in S]
        mu = [-a0_ * zz * zz for zz in zet]
        tR = min(abs(zz.real) for zz in zet)
        pref = w
        for r in range(k):
            pref *= (-1) ** p[r] * zet[r] ** (2 * p[r]) / factorial(p[r])
        gauss = exp(-a0_ * tR ** 2 / 2)
        j = random.choice([1, 2, 3, 5, 10, 25, 40])
        Mj = pref * Fdisc(mu, N, j)
        bnd = exp(a0_ * v * v) * w * np.prod([2 ** (pr - 1) * ((2 / a0_) ** pr + abs(v) ** (2 * pr)) for pr in p]) * gauss
        worstD = max(worstD, abs(Mj) / bnd)
        if all(pr == 1 for pr in p):
            Mc = pref * complex(dd_contour(np.array([mu]), 1.0)[0])
            bndc = 2.0 ** (-N) * exp(a0_ * v * v) * (2 / a0_ + v * v) ** N * gauss
            worstC = max(worstC, abs(Mc) / bndc)
    check("U2 strip lemma", worstD <= 1 and worstC <= 1, cases=400, max_disc_over_bound=f"{worstD:.3f}",
          max_cont_over_bound=f"{worstC:.3f}")

    # ================================================================ U3 complex circle lemma
    C1 = 3.373
    mp.mp.dps = 50
    worst = 0.0
    for trial in range(70):
        k = random.randint(1, 4)
        N = random.randint(k, k + 2)
        m = random.randint(2, 14)
        base = -random.uniform(0, 6)
        wR = random.uniform(0, 0.5)
        mu = [mp.mpc(base + wR * random.random(), random.uniform(-0.5, 0.5)) for _ in range(k + 1)]
        s = sum(mp.mpf(c.numerator) / c.denominator * Fdisc(mu, N, j, lib=mp) for j, c in enumerate(cw(m), 1))
        if k == N:
            cen = sum(mu) / len(mu)
            Q = 256
            J0 = 0
            for q in range(Q):
                zq = cen + 2 * mp.e ** (2j * mp.pi * q / Q)
                val = mp.e ** zq * (zq - cen)
                for x_ in mu:
                    val /= (zq - x_)
                J0 += val
            s -= J0 / Q
        maxre = max(mp.re(x_) for x_ in mu)
        bound = 6.106 * sqrt(m) * 2.0 ** (-m) / factorial(m) * 2 ** (N - k) * (2 * C1) ** (k + 1) * mp.e ** maxre
        worst = max(worst, float(abs(s) / bound))
    check("U3 complex circle lemma", worst <= 1, cases=70, max_err_over_bound=f"{worst:.2e}")

    # ================================================================ U4 G bound
    R = 3.24
    zz = R * np.exp(1j * np.linspace(0, 2 * pi, 400001))
    gmax = float(np.abs(zz / np.expm1(zz)).max())
    prov = exp(R / 2) * (R / 2) / sin(R / 2)
    check("U4 constant C_1", gmax <= C1 + 1e-3 and gmax <= prov,
          max_G_on_disc=f"{gmax:.4f} (paper: C_1 approx 3.373)",
          product_formula_bound=f"{prov:.3f} (paper: 8.196)")
    elapsed()

    # ================================================================ U5 UC_b norms of T_{N,j}
    H4 = run_jobs(h4_job, [(a0_, tau, j, 4, 28, 2) for a0_ in (0.5, 1.0) for tau in (0.05, 0.5)
                           for j in (1, 2, 4, 8, 16, 32)])
    ok, worst = True, 0.0
    tab5 = {}
    for r in H4:
        A = max(1, 1 / r["a0"])
        for N, val in r["ucb"].items():
            bnd = (2 / sqrt(pi)) * E_ * 3 ** (N - 1) * (3 / r["a0"]) ** N * A ** 0.25 * sqrt(5.545 + 0.351 * N)
            worst = max(worst, val / bnd)
            ok &= val <= bnd
            tab5.setdefault((r["a0"], r["tau"], N), []).append(val)
    unif = max(max(v) / min(v) for v in tab5.values())
    check("U5 UC_b Dyson coefficients uniform in j <= 32", ok and unif < 2.0 and worst <= 0.024,
          max_norm_over_bound=f"{100 * worst:.2f}% (paper: no more than 2.3%)",
          max_over_min_in_j=round(unif, 3))
    elapsed()

    # ================================================================ U7 one-step orders
    j1 = [(base, ref, h, 1.0, eps) for eps in (0.3, 0.1) for h in (0.2, 0.1, 0.05, 0.025, 0.0125, 0.00625)
          for base, ref in (("left", "L"), ("weyl", "L"), ("weyl", "LW"), ("weylc", "L"))]
    H1 = run_jobs(h1_job, j1)
    groups = {}
    for r in H1:
        groups.setdefault((r["base"], r["ref"], r["eps"]), []).append(r)
    slopes = {}
    for key, L in groups.items():
        L.sort(key=lambda r: r["h"])
        hs = np.log([r["h"] for r in L[:4]])
        slopes[key] = float(np.polyfit(hs, np.log([r["ucb"] for r in L[:4]]), 1)[0])
    cC = (1 + 4 * exp(-1.5)) / (2 * sqrt(pi))
    thC = {}
    for eps in (0.3, 0.1):
        xs = np.linspace(0, 2 * pi, 200001)
        sup = float(np.max(eps * np.abs(np.sin(xs)) / np.sqrt(1 + eps * np.cos(xs))))
        r = min(groups[("left", "L", eps)], key=lambda r: r["h"])
        thC[eps] = r["ucb"] / (cC * sqrt(r["h"]) * sup)
    okS = all(abs(slopes[("left", "L", e)] - 0.5) < 0.08 and abs(slopes[("weylc", "L", e)] - 1) < 0.08
              and abs(slopes[("weyl", "LW", e)] - 1) < 0.08 and abs(slopes[("weyl", "L", e)] - 0.5) < 0.08
              for e in (0.3, 0.1))
    pap = {("left", "L"): 0.497, ("weyl", "L"): 0.494, ("weyl", "LW"): 0.988, ("weylc", "L"): 1.012}
    okP = all(abs(slopes[(b, r_, 0.3)] - v) < 0.0015 for (b, r_), v in pap.items())
    check("U7 one-step exponents at eps = 0.3", okS and okP,
          left=f"{slopes[('left', 'L', 0.3)]:.3f} (paper 0.497)",
          RW_vs_L=f"{slopes[('weyl', 'L', 0.3)]:.3f} (paper 0.494)",
          RW_vs_LW=f"{slopes[('weyl', 'LW', 0.3)]:.3f} (paper 0.988)",
          Rsharp_vs_L=f"{slopes[('weylc', 'L', 0.3)]:.3f} (paper 1.012)")
    check("U7 ratio to the sqrt(h) theorem constant at h = 0.00625", abs(thC[0.3] - 0.999) < 0.0015,
          eps_03=f"{thC[0.3]:.4f} (paper 0.999)", eps_01=f"{thC[0.1]:.4f}")
    elapsed()

    # ================================================================ U8 global error ~ C/j
    H3 = run_jobs(h3_job, [(base, 0.5, j, 1.0, 0.3) for base in ("left", "weylc") for j in (1, 2, 4, 8, 16, 32, 64)])
    s8 = {}
    for base in ("left", "weylc"):
        L = sorted([r for r in H3 if r["base"] == base], key=lambda r: r["j"])
        js = np.log([r["j"] for r in L])
        s8[base] = (float(np.polyfit(js[2:], np.log([r["ucb"] for r in L[2:]]), 1)[0]), L[-1]["j"] * L[-1]["ucb"])
    check("U8 global error ||R(tau/j)^j - e^{tau L}|| ~ C/j", all(abs(v[0] + 1) < 0.05 for v in s8.values()),
          **{b: f"slope {v[0]:.3f}, 64*err {v[1]:.4f}" for b, v in s8.items()})

    # ================================================================ U9 first variation, corrected Weyl
    res9 = {}
    for h in (0.1, 0.01, 0.001):
        zeta = np.linspace(-12, 12, 2 ** 14)
        sups = []
        for eta in (1, -1):
            zm = zeta + eta * sqrt(h) / 2
            D = -zeta ** 2 * np.exp(-zm ** 2) * (1 - np.exp(-h / 4) * np.sinc(1j * sqrt(h) * zm / pi).real)
            sups.append(np.abs(D).max())
        res9[h] = max(sups) / h
    s_ = np.linspace(0, 20, 200001)
    lim = float(np.max(s_ * np.exp(-s_) * np.abs(0.25 - s_ / 6)))
    meas = {eps: min(groups[("weylc", "L", eps)], key=lambda r: r["h"])["l2"] / (eps * 0.00625) for eps in (0.3, 0.1)}
    okW = abs(res9[0.001] - lim) < 0.01 and all(abs(v - lim) / lim < 0.15 for v in meas.values())
    check("U9 first variation of the corrected Weyl step is O(h)", okW, limit=round(lim, 4),
          sup_over_h={k: round(float(v), 4) for k, v in res9.items()},
          full_step_l2_over_eps_h={k: round(v, 4) for k, v in meas.items()})
    elapsed()

    # ================================================================ U6 rates
    K2, P2 = 10, 4
    if FULL:
        plan = [("left", "p1", 0.3, [2, 4, 8, 12]), ("left", "p1", 0.1, [4, 8, 12]),
                ("weylc", "p1", 0.3, [2, 4, 8, 12]), ("weylc", "p1", 0.1, [4, 8, 12]),
                ("left", "p13", 0.3, [4, 16, 32]), ("weyl", "p1", 0.3, [2, 4, 8])]
    else:
        plan = [("left", "p1", 0.3, [2, 4, 8]), ("left", "p1", 0.1, [4, 8]),
                ("weylc", "p1", 0.3, [2, 4, 8]), ("weylc", "p1", 0.1, [4]),
                ("left", "p13", 0.3, [4, 16]), ("weyl", "p1", 0.3, [2, 4, 8])]
    jobs = []
    for base, rule, eps, nl in plan:
        refs = ("L", "LW") if base == "weyl" else ("L",)
        for n in nl:
            for q in range(P2):
                jobs.append((base, rule, n, q / P2, 1.0, eps, 1.0, K2, 40, refs))
    jobs.sort(key=lambda a: -a[2])
    grp = {}
    for r in run_jobs(h2_job, jobs):
        grp.setdefault((r["base"], r["rule"], r["eps"], r["n"]), []).append(r)
    ok_tab, ratios, pb = True, [], []
    weyl_lw = {}
    for base, rule, eps, nl in plan:
        rows = []
        for n in nl:
            rs = sorted(grp[(base, rule, eps, n)], key=lambda r: r["theta"])
            th = [r["theta"] for r in rs]
            ucb = ucb_norm([r["D_L"] for r in rs], th, K2, P2)
            l2 = l2_norm([r["D_L"] for r in rs])
            nS = ucb_norm([r["Sn"] for r in rs], th, K2, P2)
            if base != "weyl":
                ratios.append(ucb / l2)
                pb.append(nS)
            else:
                weyl_lw[n] = ucb_norm([r["D_LW"] for r in rs], th, K2, P2)
            ref = PAPER[(base, rule, eps)].get(n)
            if ref is not None:
                good = agrees(ucb, ref)
                ok_tab &= good
                rows.append(f"n={n}: {ucb:.2e} (paper {ref:.3g}{'' if good else ', MISMATCH'})")
            else:
                rows.append(f"n={n}: {ucb:.2e}")
        rule_s = "m = n" if rule == "p1" else "m = ceil(2 tau^(-1/3))"
        print(f"    {NAMES[base]}, {rule_s}, eps={eps}: " + "; ".join(rows))
    check("U6 UC_b rate table agrees with the paper (printed digits)", ok_tab)
    rows, okw = [], True
    for n, v in sorted(weyl_lw.items()):
        good = agrees(v, PAPER_WEYL_LW[n])
        okw &= good
        rows.append(f"n={n}: {v:.2e} (paper {PAPER_WEYL_LW[n]:.1e}{'' if good else ', MISMATCH'})")
    check("U6 plain Weyl R^W against e^{tL^W}", okw, values="; ".join(rows))
    check("U6 ratio UC_b / L^2 error", 0.97 <= min(ratios) and max(ratios) <= 2.43,
          range=f"[{min(ratios):.2f}, {max(ratios):.2f}] (paper, all runs: [0.98, 2.42])")
    check("U6 power bound", max(pb) <= 1.0025, max_norm_Sn_ucb=f"{max(pb):.5f} (paper: <= 1.002)")

    print(f"elapsed {time.time() - T0:.1f} s")
    allok = all(CHECKS)
    print(f"all checks passed: {allok}")
    sys.exit(0 if allok else 1)


if __name__ == "__main__":
    main()
