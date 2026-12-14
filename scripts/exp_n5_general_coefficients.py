#!/usr/bin/env python3
r"""Experiment N5 (general coefficient classes) of the paper
"Chernoff approximations on UC_b: an impossibility theorem for finite-reading schemes and an
exponential rate for a model class of coefficients"
(Section "Numerical experiments", subsection "Experiment N5: general coefficient classes", the
table of UC_b errors and the bullet points following it).

Operator: L = a d^2 + b d + c on the line with 2 pi-periodic coefficients a = 1 + eps*phi,
b = eps*beta, c = eps*gamma.  One step is the frozen Gaussian with drift and potential (left
quantisation), R(h) = Op_L(exp(h(-a xi^2 + i b xi + c))); the Chernoff function is
S(tau) = sum_{j<=m} c_j^{(m)} R(tau/j)^j with the in-step Richardson weights
c_j^{(m)} = (-1)^{m-j} j^m / (j!(m-j)!), and m = n (or m = ceil(2 tau^{-1/3})).  We report
||S(1/n)^n - e^{L}|| in UC_b and L^2 (t = 1, a0 = 1).

Method.  Operators of the form sum_k e^{ikx} m_k(D) are fibred over Bloch fibres
theta in {0, 1/4, 1/2, 3/4} (modes theta + n, |n| <= K); the UC_b norm is sup_x int |K(x,y)| dy of
the 8 pi-periodised kernel reconstructed from the four fibres, the L^2 norm is the maximum fibre
spectral norm; e^{tL} is the matrix exponential of the Galerkin matrix of L.  Windows K = 12, 14,
16, 19 for eps = 0.1, 0.3, 0.5, 0.7 and K = 20 for the Poisson coefficient (Fourier series cut at
|k| <= 44), as in the paper.

Coefficients: cos x; phi1 = 0.6 cos x + 0.4 sin 2x; the strip-analytic "Poisson" coefficient
hat(phi)_k = 2^{-|k|-1}; and the "drift" model a = 1 + eps cos x, b = eps sin x, c = (eps/2) cos x.

What is printed.
  V1  G bounds used in the complex rectangle-sector lemma (|G| <= 6.30(1+s); paper: margin 2.1).
  V2  complex rectangle-sector lemma for the exact Richardson branch error (mpmath, 80 digits;
      paper: margin >= 2e7).
  V3  strip lemma with the lower-order symbols (paper: margin 2.6).
  V4  the constants eps_0, kappa of the general-coefficient theorems for the test coefficients.
  V5  UC_b errors of the table.  Default mode: long double (x87 extended precision, unit
      round-off about 1e-19), n = 4 and n = 8 for all 12 rows of the table (sufficient there
      because sum_j |c_j| is at most about 2e4 for m <= 8); every value is printed next to the
      paper value and must agree to 2%.  Also ||S^n||_{UC_b}
      and the UC_b/L^2 ratio.
  V6  the cube-root depth rule m = ceil(2 tau^{-1/3}) at n = 4, 8, 16, 32 (phi1, Poisson, drift,
      eps = 0.3).
  --full additionally recomputes, in 34-digit arithmetic (mpmath), the whole table n = 1..16, the
      slopes over n = 4..12, the window check K versus K + 3 (entries marked with a dagger in
      the paper), and the first variation of S(1/n)^n - e^L for the Poisson coefficient on the
      whole frequency line (|xi0| <= 90, |eta| <= 70), which identifies the single long jumps
      |eta| = 7, 8, 13, 14, 20, 26 at n = 4, ..., 16 (paper: slope -1.56).

Usage:  python3 exp_n5_general_coefficients.py          (default, about 1 minute on a laptop)
        python3 exp_n5_general_coefficients.py --full   (several hours on one core; uses up to
                                                         4 worker processes)
Exit status 0 iff all checks pass.  Requires numpy, scipy, mpmath.
"""
import cmath
import os
import random
import sys
import time
from fractions import Fraction
from math import ceil, cos, e as E_, exp, factorial, log, pi, sqrt, atan

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import numpy as np
import mpmath as mp
import scipy.fft

FULL = "--full" in sys.argv
T0 = time.time()
CHECKS = {}
random.seed(135)


def check(name, ok, paper=None, **info):
    CHECKS[name] = bool(ok)
    msg = f"[{'PASS' if ok else 'FAIL'}] {name}: " + ", ".join(f"{k}={v}" for k, v in info.items())
    if paper:
        msg += f"   (paper: {paper})"
    print(msg, flush=True)


def cw(m):
    """Richardson weights c_j^{(m)}, j = 1..m (exact rationals)."""
    return [Fraction((-1) ** (m - j) * j ** m, factorial(j) * factorial(m - j)) for j in range(1, m + 1)]


def G(z):
    z = np.asarray(z, complex)
    out = np.ones_like(z)
    nz = np.abs(z) > 1e-12
    out[nz] = z[nz] / np.expm1(z[nz])
    return out


# ================================================================ V1  G bounds (complex rectangle-sector lemma)
def check_V1():
    th = np.linspace(0, 2 * pi, 200001)
    g_small = float(np.abs(G((pi / 2) * np.exp(1j * th))).max())
    g_mid = float(np.abs(G(3.75 * np.exp(1j * th))).max())
    c_ang = cos(pi / 6 + atan(0.75))
    worst1 = 0.0
    for trial in range(300):
        s = random.choice([0.0, 0.3, 1.0, 3.0, 10.0, 25.0]) * random.random()
        lo = -random.uniform(0, 40)
        k = random.randint(1, 4)
        re = [lo] + [lo + 2 * s * random.random() for _ in range(k - 1)] + [lo + 2 * s]
        mus = np.array([complex(x, random.uniform(-0.25, 0.25)) for x in re])
        s_true = (mus.real.max() - mus.real.min()) / 2
        x0, x1, y1 = mus.real.min() - 1, mus.real.max() + 1, 1.25
        tt = np.linspace(0, 1, 120)
        W = np.concatenate([x0 + (x1 - x0) * tt - 1j * y1, x1 + 1j * (-y1 + 2 * y1 * tt),
                            x1 - (x1 - x0) * tt + 1j * y1, x0 + 1j * (y1 - 2 * y1 * tt)])
        rho1 = pi / (2 * (2 * s_true + 2.5))
        ph = np.linspace(-pi, pi, 241)
        U = np.concatenate([rho1 * np.exp(1j * ph), 1.5 * np.exp(1j * np.linspace(-pi / 6, pi / 6, 41)),
                            np.linspace(rho1, 1.5, 80) * np.exp(1j * pi / 6),
                            np.linspace(rho1, 1.5, 80) * np.exp(-1j * pi / 6)])
        for mu in mus:
            V = np.outer(U, W - mu)
            gm = max(np.abs(G(V)).max(), np.abs(G(-V)).max())
            worst1 = max(worst1, gm / (6.30 * (1 + s_true)))
    check("V1_G_bounds_complex_rectangle_sector",
          abs(g_small - 1.983) < 2e-3 and abs(g_mid - 3.840) < 2e-3 and worst1 <= 1 and abs(1 / c_ang - 2.5457) < 1e-3,
          max_G_disc_pi_over_2=round(g_small, 4), max_G_disc_3p75=round(g_mid, 4), one_over_cos=round(1 / c_ang, 4),
          max_G_over_6p30_1ps=f"{worst1:.3f}", margin=f"{1 / worst1:.2f}",
          paper="|G| <= 6.30(1+s) with margin 2.1")


# ================================================================ discrete branch multiplier F(1/j)
def Fdisc_mp(mu, N, j):
    k = len(mu) - 1
    if j < k:
        return mp.mpc(0)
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


def Fdisc_np(mu, N, j):
    k = len(mu) - 1
    if j < k:
        return 0j
    u = 1.0 / j
    ws = [cmath.exp(u * x) for x in mu]
    M = j - k
    cur = [ws[0] ** i for i in range(M + 1)]
    for w in ws[1:]:
        new, acc = [], 0j
        for i in range(M + 1):
            acc = acc * w + cur[i]
            new.append(acc)
        cur = new
    return u ** N * cmath.exp(u * sum(mu[:k])) * cur[M]


def divdiff_exp(mu):
    """Integral over the unit simplex of prod e^{mu_r s_r} = divided difference of e^z.

    For well-separated nodes the explicit formula sum_r e^{mu_r} / prod_{s != r} (mu_r - mu_s) is
    used.  When two nodes are closer than 10^{-dps/4} times the node scale its denominators are
    tiny and the sum cancels catastrophically, so the divided difference is computed instead as the
    (k, 0) entry of exp(B), B lower bidiagonal with diagonal mu and unit subdiagonal (Opitz), which
    is valid for arbitrary, also coinciding, nodes."""
    scale = max(1, max(abs(x) for x in mu))
    sep = min((abs(x - y) for r, x in enumerate(mu) for y in mu[r + 1:]), default=mp.inf)
    if sep < scale * mp.mpf(10) ** (-mp.mp.dps / 4):
        k = len(mu) - 1
        B = mp.zeros(k + 1, k + 1)
        for r, x in enumerate(mu):
            B[r, r] = x
            if r > 0:
                B[r, r - 1] = 1
        return mp.expm(B)[k, 0]
    tot = mp.mpc(0)
    for r, x in enumerate(mu):
        den = mp.mpc(1)
        for s_, y in enumerate(mu):
            if s_ != r:
                den *= (x - y)
        tot += mp.e ** x / den
    return tot


# ================================================================ V2  complex rectangle-sector lemma
def check_V2():
    mp.mp.dps = 80
    worst2, nc2, spreads = 0.0, 0, []
    for trial in range(90):
        k = random.randint(1, 4)
        N = random.randint(k, k + 2)
        m = random.randint(2, 14)
        s = random.choice([0.2, 1.0, 4.0, 10.0, 25.0]) * random.random()
        lo = -random.uniform(0, 30)
        re = sorted([lo] + [lo + 2 * s * random.random() for _ in range(k - 1)] + [lo + 2 * s])
        random.shuffle(re)
        mu = [mp.mpc(x, random.uniform(-0.25, 0.25)) for x in re]
        val = mp.mpc(0)
        for j, c in enumerate(cw(m), 1):
            val += mp.mpf(c.numerator) / c.denominator * Fdisc_mp(mu, N, j)
        if k == N:
            val -= divdiff_exp(mu)
        s_true = (max(mp.re(x) for x in mu) - min(mp.re(x) for x in mu)) / 2
        bound = (4.98 * 6.30 ** (k + 1) * 1.5 ** (N - k) * (1 + s_true) ** (k + 3) * ((10 / mp.pi) * (1 + s_true)) ** m
                 * mp.e ** max(mp.re(x) for x in mu) / mp.factorial(m))
        worst2 = max(worst2, float(abs(val) / bound))
        spreads.append(float(s_true))
        nc2 += 1
    check("V2_complex_rectangle_sector_lemma", worst2 <= 1, cases=nc2, max_half_spread=round(max(spreads), 2),
          max_err_over_bound=f"{worst2:.2e}", margin=f"{1 / worst2:.1e}", paper="margin >= 2e7")


# ================================================================ V3  strip lemma with lower-order symbols
def comps(n):
    if n == 0:
        yield []
        return
    for f in range(1, n + 1):
        for rest in comps(n - f):
            yield [f] + rest


def check_V3():
    worstD = worstC = 0.0
    nc3 = 0
    for trial in range(500):
        a0_ = random.choice([0.5, 1.0, 2.0])
        tau = random.choice([0.002, 0.01, 0.05])
        N = random.randint(1, 4)
        p = random.choice(list(comps(N)))
        k = len(p)
        d = random.choice([1, 2, 5])
        etas = [random.uniform(-d, d) * pr for pr in p]
        types = [[random.choice("abc") for _ in range(pr)] for pr in p]
        rho = random.choice([0.05, 0.3, 0.5, 1.0])
        v = rho * random.uniform(-1, 1)
        x = random.choice([random.uniform(-1, 1), random.uniform(-5, 5) / sqrt(a0_)])
        z = complex(x, v)
        S = np.concatenate([[0], np.cumsum(etas)]) * sqrt(tau)
        zet = [z + s_ for s_ in S]
        mu = [-a0_ * zz * zz for zz in zet]
        tR = min(abs(zz.real) for zz in zet)
        sym = {"a": lambda q: -q * q, "b": lambda q: 1j * sqrt(tau) * q, "c": lambda q: tau + 0j}
        pref = 1.0 + 0j
        for r in range(k):
            for ty in types[r]:
                pref *= sym[ty](zet[r])
            pref /= factorial(p[r])
        gauss = exp(-a0_ * tR ** 2 / 2)
        w2 = v * v + tau
        j = random.choice([1, 2, 3, 5, 10, 25, 60])
        Mj = pref * Fdisc_np(mu, N, j)
        bnd = exp(a0_ * v * v) * np.prod([2 ** (pr - 1) * ((2 / a0_) ** pr + w2 ** pr) for pr in p]) * gauss
        worstD = max(worstD, abs(Mj) / bnd)
        if all(pr == 1 for pr in p):
            mp.mp.dps = 40
            if len(set(np.round(mu, 12))) == len(mu):
                Mc = pref * complex(divdiff_exp([mp.mpc(q) for q in mu]))
                bndc = exp(a0_ * v * v) * (2 / a0_ + w2) ** N * gauss
                worstC = max(worstC, abs(Mc) / bndc)
        nc3 += 1
    check("V3_strip_lemma_lower_order_symbols", worstD <= 1 and worstC <= 1, cases=nc3,
          max_disc_over_bound=f"{worstD:.3f}", max_cont_over_bound=f"{worstC:.3f}",
          margin=f"{1 / max(worstD, worstC):.2f}", paper="lower-order strip bound with margin 2.6")


# ================================================================ V4  constants
def check_V4():
    C1 = 3.373                      # numerical value of C_1 (the analytical bound is 8.196)
    a0 = 1.0
    A = max(1, 1 / a0)
    kappa = min(1, 1 / a0) / 130
    epsU = min(a0 / 134, 1 / (32 * A * C1))
    epsU3 = min(a0 / 135, 1 / (32 * A * C1))
    rho_ = log(2) / 2
    q = exp(rho_) / 2
    Kr = q / (1 - q)
    eps0_phi1 = epsU / 1.0
    eps0_pois = epsU / Kr
    kappa_pois = kappa / (4.02 / rho_) ** 2
    eps0_drift = epsU3 / 2.5
    etas = []
    for beta in (1 / 3, 0.5, 2 / 3, 0.75, 0.9):
        sig = max(0.0, 1 - 1 / (2 * beta))
        alpha = 1 / 6 if beta <= 0.5 else min(1 / 6, (1 - beta) / (2 * (5 * beta - 1)))
        etas.append(0.5 - sig - alpha * (1.5 + sig))
    check("V4_constants", all(x > 0 for x in etas) and eps0_pois > 0, epsU=round(epsU, 5),
          eps0_phi1=f"{eps0_phi1:.2e}", kappa_d_phi1=f"{kappa / 4:.2e}", eps0_poisson=f"{eps0_pois:.2e}",
          kappa_poisson=f"{kappa_pois:.2e}", eps0_drift=f"{eps0_drift:.2e}",
          paper="phi1 with a0 = 1: kappa_d = 1.9e-3, eps0 = 7.5e-3 with the numerical value C1 = 3.373")


# ================================================================ coefficient families (Fourier coefficients)
COS = {1: ("0.5", "0"), -1: ("0.5", "0")}                                        # cos x
PHI1 = {1: ("0.3", "0"), -1: ("0.3", "0"), 2: ("0", "-0.2"), -2: ("0", "0.2")}   # 0.6 cos x + 0.4 sin 2x
POIS44 = {k: (repr(0.5 * 0.5 ** abs(k)), "0") for k in range(-44, 45) if k}      # hat(phi)_k = 2^{-|k|-1}
SIN = {1: ("0", "-0.5"), -1: ("0", "0.5")}                                       # sin x
HCOS = {1: ("0.25", "0"), -1: ("0.25", "0")}                                     # 0.5 cos x

CASES = {}
for e in ("0.3", "0.5", "0.7"):
    CASES[f"cos|eps={e}"] = dict(phi=COS, beta={}, gam={}, eps=e)
for e in ("0.1", "0.3", "0.5"):
    CASES[f"phi1|eps={e}"] = dict(phi=PHI1, beta={}, gam={}, eps=e)
for e in ("0.1", "0.3", "0.5"):
    CASES[f"pois|eps={e}"] = dict(phi=POIS44, beta={}, gam={}, eps=e)
for e in ("0.1", "0.3", "0.5"):
    CASES[f"drift|eps={e}"] = dict(phi=COS, beta=SIN, gam=HCOS, eps=e)
KOF = {"0.1": 12, "0.3": 14, "0.5": 16, "0.7": 19}


def kmain(name):
    return 20 if name.startswith("pois") else KOF[CASES[name]["eps"]]


# values of the paper table (UC_b error, m = n); None = not reported / window-limited
PAPER = {
    "cos|eps=0.3": {4: 5.75e-5, 8: 4.70e-10, 12: 1.35e-15, 16: 2.7e-21},
    "cos|eps=0.5": {4: 2.91e-4, 8: 1.05e-8, 12: 1.86e-13, 16: 3.8e-17},
    "cos|eps=0.7": {4: 1.08e-3, 8: 1.14e-7, 12: 4e-11, 16: 5e-13},
    "phi1|eps=0.1": {4: 3.17e-5, 8: 4.15e-10, 12: 5.08e-15, 16: 2.58e-20},
    "phi1|eps=0.3": {4: 3.23e-4, 8: 4.37e-8, 12: 4.83e-12, 16: 1.05e-16},
    "phi1|eps=0.5": {4: 1.12e-3, 8: 6.06e-7, 12: 1.97e-10, 16: 1.5e-14},
    "pois|eps=0.1": {4: 3.47e-4, 8: 6.69e-7, 12: 2.12e-9, 16: 1.1e-12},
    "pois|eps=0.3": {4: 1.27e-3, 8: 4.74e-6, 12: 2.79e-8, 16: 1.0e-10},
    "pois|eps=0.5": {4: 2.46e-3, 8: 1.62e-5, 12: 1.61e-7, 16: 2.1e-10},
    "drift|eps=0.1": {4: 5.04e-6, 8: 2.98e-12, 12: 8.19e-19, 16: 1.77e-25},
    "drift|eps=0.3": {4: 9.97e-5, 8: 8.40e-10, 12: 2.44e-15, 16: 1.16e-20},
    "drift|eps=0.5": {4: 5.30e-4, 8: 1.94e-8, 12: 7.4e-13, 16: 1.7e-16},
}
PAPER_SLOPE = {"cos|eps=0.3": -3.06, "cos|eps=0.5": -2.66, "cos|eps=0.7": -2.0, "phi1|eps=0.1": -2.83,
               "phi1|eps=0.3": -2.25, "phi1|eps=0.5": -1.94, "pois|eps=0.1": -1.49, "pois|eps=0.3": -1.34,
               "pois|eps=0.5": -1.21, "drift|eps=0.1": -3.68, "drift|eps=0.3": -3.06, "drift|eps=0.5": -2.58}
PAPER_P13 = {"drift|eps=0.3": 1.1e-12, "phi1|eps=0.3": 6.3e-11, "pois|eps=0.3": 4.5e-8}   # at n = 32


def depth(rule, n):
    if rule == "p1":
        return n
    return max(1, int(ceil(2.0 * (1.0 / n) ** (-1.0 / 3))))


# ================================================================ fibre computation, extended precision
LD = np.longdouble
CLD = np.clongdouble


def mpow_ld(X, e):
    P_, B_ = None, X
    while e:
        if e & 1:
            P_ = B_ if P_ is None else P_ @ B_
        e >>= 1
        if e:
            B_ = B_ @ B_
    return P_


def expm_ld(A):
    """Matrix exponential by Taylor scaling and squaring in long double."""
    nrm = float(np.abs(A).sum(axis=0).max())
    s = max(0, int(ceil(np.log2(max(nrm, 1e-300)))) + 1)
    X = A / LD(2.0 ** s)
    T = np.eye(A.shape[0], dtype=CLD)
    term = np.eye(A.shape[0], dtype=CLD)
    for k in range(1, 40):
        term = term @ X / LD(k)
        T = T + term
    for _ in range(s):
        T = T @ T
    return T


def fibre_np(name, theta, K, rule, nlist):
    """Fibre matrices of e^{L}, S(1/n)^n - e^{L} and S(1/n)^n for one Bloch fibre, in long double
    (x87 extended precision, unit round-off about 1e-19 on x86-64)."""
    cs = CASES[name]
    eps, a0 = LD(cs["eps"]), LD(1)
    co = {key: {k: CLD(LD(v[0]) + 1j * LD(v[1])) for k, v in cs[key].items()} for key in ("phi", "beta", "gam")}
    mass = float(sum(abs(complex(v)) for v in co["phi"].values()))
    n_ = np.arange(-K, K + 1)
    xi = LD(theta) + n_.astype(LD)
    Gd = 2 * K + 1
    L = np.diag(-a0 * xi ** 2).astype(CLD)
    for r in range(Gd):
        for c in range(Gd):
            k = r - c
            v = CLD(0)
            if k in co["phi"]:
                v += -eps * co["phi"][k] * xi[c] ** 2
            if k in co["beta"]:
                v += eps * co["beta"][k] * 1j * xi[c]
            if k in co["gam"]:
                v += eps * co["gam"][k]
            L[r, c] += v
    E = expm_ld(L)
    grids = {}
    pi_ld = LD(4) * np.arctan(LD(1))

    def grid(NX):
        xs = 2 * pi_ld * np.arange(NX).astype(LD) / NX
        out = {}
        for key in ("phi", "beta", "gam"):
            f = np.zeros(NX, dtype=LD)
            for k, c in co[key].items():
                f = f + (c * np.exp(1j * k * xs)).real
            out[key] = f
        return out

    def Rmat(h):
        xmax2 = min(float(np.abs(xi).max()) ** 2, 83.0 / (float(h) * max(1e-3, 1 - float(eps) * mass)))
        z = float(h) * float(eps) * mass * xmax2
        NX = 128 if z < 4 else int(64 * ceil((128 + 8 * z) / 64))
        if NX not in grids:
            grids[NX] = grid(NX)
        g = grids[NX]
        # vals[l, c] = exp(h sigma(x_l, xi_c))
        vals = np.exp(h * (-(a0 + eps * g["phi"])[:, None] * xi[None, :] ** 2
                           + 1j * eps * g["beta"][:, None] * xi[None, :] + eps * g["gam"][:, None]))
        F = scipy.fft.fft(vals, axis=0) / NX         # F[k mod NX, c] = (1/NX) sum_l vals e^{-ikx_l}
        kk = (n_[:, None] - n_[None, :]) % NX        # k = r - c
        return F[kk, np.arange(Gd)[None, :]]

    Rc = {}
    recs = []
    for n in nlist:
        m = depth(rule, n)
        S = np.zeros((Gd, Gd), CLD)
        for j, c in enumerate(cw(m), start=1):
            key = n * j
            if key not in Rc:
                Rc[key] = Rmat(LD(1) / LD(key))
            S = S + LD(c.numerator) / LD(c.denominator) * mpow_ld(Rc[key], j)
        Sn = mpow_ld(S, n)
        recs.append(dict(n=n, m=m, D=(Sn - E).astype(complex), Sn=Sn.astype(complex)))
    return E.astype(complex), recs


# ================================================================ fibre computation, 34 digits (--full)
DPS = 34


def fibre_mp(args):
    name, theta, K, rule, nlist = args
    mp.mp.dps = DPS
    cs = CASES[name]
    a0, eps, t = mp.mpf(1), mp.mpf(cs["eps"]), mp.mpf(1)
    Gd = 2 * K + 1
    xi = [mp.mpf(theta) + n for n in range(-K, K + 1)]

    def mpc(v):
        return mp.mpc(mp.mpf(v[0]), mp.mpf(v[1]))
    co = {key: {k: mpc(v) for k, v in cs[key].items()} for key in ("phi", "beta", "gam")}
    mass = float(sum(abs(v) for v in co["phi"].values()))
    L = mp.matrix(Gd, Gd)
    for c in range(Gd):
        L[c, c] = -a0 * xi[c] ** 2
        for r in range(Gd):
            k = r - c
            v = mp.mpc(0)
            if k in co["phi"]:
                v += -eps * co["phi"][k] * xi[c] ** 2
            if k in co["beta"]:
                v += eps * co["beta"][k] * mp.mpc(0, 1) * xi[c]
            if k in co["gam"]:
                v += eps * co["gam"][k]
            L[r, c] += v
    E = np.array(mp.expm(L * t).tolist(), dtype=object)

    def grid(NX):
        xs = [2 * mp.pi * l / NX for l in range(NX)]
        out = {}
        for key in ("phi", "beta", "gam"):
            out[key] = [mp.re(sum(c * mp.e ** (mp.mpc(0, k) * x) for k, c in co[key].items())) if co[key] else mp.mpf(0)
                        for x in xs]
        tw = [[mp.e ** (mp.mpc(0, -k) * x) for x in xs] for k in range(-2 * K, 2 * K + 1)]
        return out, tw
    grids = {}

    def Rmat(h):
        # adaptive number of trapezoid nodes: aliasing below 1e-33 where the Gaussian is not negligible
        xmax2 = min(float(max(abs(x) for x in xi)) ** 2, 83.0 / (float(h) * max(1e-3, 1 - float(eps) * mass)))
        z = float(h) * float(eps) * mass * xmax2
        NX = 128 if z < 4 else int(64 * ceil((128 + 8 * z) / 64))
        if NX not in grids:
            grids[NX] = grid(NX)
        gv, tw = grids[NX]
        M = np.array([[mp.mpc(0)] * Gd for _ in range(Gd)], dtype=object)
        for c in range(Gd):
            x2 = xi[c] ** 2
            vals = [mp.e ** (h * (-(a0 + eps * gv["phi"][l]) * x2 + mp.mpc(0, 1) * eps * gv["beta"][l] * xi[c]
                                  + eps * gv["gam"][l])) for l in range(NX)]
            for r in range(Gd):
                row = tw[r - c + 2 * K]
                M[r, c] = mp.fsum(v * w for v, w in zip(vals, row)) / NX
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

    def tocomplex(X):
        return np.array([[complex(X[r, c]) for c in range(Gd)] for r in range(Gd)])
    Rc = {}
    recs = []
    for n in nlist:
        m = depth(rule, n)
        S = np.array([[mp.mpc(0)] * Gd for _ in range(Gd)], dtype=object)
        for j, c in enumerate(cw(m), start=1):
            key = Fraction(n * j)
            if key not in Rc:
                Rc[key] = Rmat(t / (n * j))
            S = S + mp.mpf(c.numerator) / c.denominator * mpow(Rc[key], j)
        Sn = mpow(S, n)
        recs.append(dict(n=n, m=m, D=tocomplex(Sn - E), Sn=tocomplex(Sn)))
    return tocomplex(E), recs


# ================================================================ norms
def ucb_norm(mats, thetas, K, P=4, NXg=48):
    """sup_x int |K(x,y)| dy of the 2 pi P-periodised kernel built from the fibre matrices."""
    n = np.arange(-K, K + 1)
    numax = K + 1.0
    dy = min(0.02, pi / (6 * numax))
    Ny = int(ceil(2 * pi * P / dy))
    ys = -pi * P + 2 * pi * P * np.arange(Ny) / Ny
    dy = 2 * pi * P / Ny
    Ey = [np.exp(-1j * np.outer(th + n, ys)) for th in thetas]

    def rows(xs):
        Ksum = 0
        for th, M, E in zip(thetas, mats, Ey):
            Ex = np.exp(1j * np.outer(xs, th + n))
            Ksum = Ksum + Ex @ M @ E
        return np.abs(Ksum).sum(axis=1) * dy / (2 * pi * P)
    xs = 2 * pi * np.arange(NXg) / NXg
    r = rows(xs)
    best = float(r.max())
    x0, w = xs[int(r.argmax())], 2 * pi / NXg
    for _ in range(3):
        xs2 = x0 + np.linspace(-w, w, 9)
        r2 = rows(xs2)
        if r2.max() > best:
            best = float(r2.max())
        x0, w = xs2[int(r2.argmax())], w / 4
    return best


def l2_norm(mats):
    return max(float(np.linalg.norm(M, 2)) for M in mats)


THETAS = [0.0, 0.25, 0.5, 0.75]


def run_case(name, K, rule, nlist, backend, pool=None):
    if backend == "np":
        res = [fibre_np(name, th, K, rule, nlist) for th in THETAS]
    else:
        res = (pool.map if pool else map)(fibre_mp, [(name, th, K, rule, nlist) for th in THETAS])
        res = list(res)
    rows = []
    for i, n in enumerate(nlist):
        Dm = [r[1][i]["D"] for r in res]
        Sm = [r[1][i]["Sn"] for r in res]
        rows.append(dict(n=n, m=res[0][1][i]["m"], ucb=ucb_norm(Dm, THETAS, K), l2=l2_norm(Dm),
                         normSn=ucb_norm(Sm, THETAS, K)))
    normE = ucb_norm([r[0] for r in res], THETAS, K)
    return rows, normE


def fmt_cmp(val, ref):
    if ref is None:
        return f"{val:.3e}"
    return f"{val:.3e} (paper {ref:.3g}, ratio {val / ref:.3f})"


# ================================================================ V5, V6  rates
def check_rates(backend, nlist, pool=None):
    tol = 0.02                      # relative agreement required with the 3-digit table entries
    ok_match, ok_norm, ratios, allrows = True, True, [], {}
    print(f"UC_b errors ||S(1/n)^n - e^L||, m = n, backend = {'mpmath %d digits' % DPS if backend == 'mp' else 'long double'}:")
    for name in CASES:
        K = kmain(name)
        eps = float(CASES[name]["eps"])
        rows, normE = run_case(name, K, "p1", nlist, backend, pool)
        allrows[name] = rows
        parts = []
        for r in rows:
            ref = PAPER[name].get(r["n"])
            parts.append(f"n={r['n']}: {fmt_cmp(r['ucb'], ref)}")
            # the 3-digit entries of the table (no dagger, no lower bound) are required to match
            exact_ref = ref is not None and r["n"] in (4, 8) or (r["n"] == 12 and name in (
                "cos|eps=0.3", "cos|eps=0.5", "phi1|eps=0.1", "phi1|eps=0.3", "pois|eps=0.1", "pois|eps=0.5",
                "drift|eps=0.1", "drift|eps=0.3")) or (r["n"] == 16 and name in (
                "phi1|eps=0.1", "drift|eps=0.1", "drift|eps=0.3"))
            if exact_ref and abs(r["ucb"] / ref - 1) > tol:
                ok_match = False
            if r["n"] <= 12:
                ratios.append(r["ucb"] / r["l2"])
        bound_norm = exp(0.5 * eps) if name.startswith("drift") else 1.0
        ok_norm &= max(r["normSn"] for r in rows) <= 1.01 * bound_norm
        print(f"  {name:15s} K={K}: " + "; ".join(parts) +
              f"; max ||S^n||_UCb = {max(r['normSn'] for r in rows):.5f}, ||e^L||_UCb = {normE:.5f}", flush=True)
        if backend == "mp":
            sig = [(r["n"], r["ucb"]) for r in rows if 4 <= r["n"] <= 12]
            sl = float(np.polyfit([q[0] for q in sig], np.log([q[1] for q in sig]), 1)[0])
            print(f"      slope of ln(err) over n = 4..12: {sl:.2f} (paper {PAPER_SLOPE[name]})")
    nob = [max(r["normSn"] for r in allrows[nm]) for nm in CASES if not nm.startswith("drift")]
    check("V5_table_entries_match_paper", ok_match, tolerance="2% on 3-digit entries",
          paper="table of Experiment N5")
    check("V5_power_bounds_and_ucb_over_l2", ok_norm and 0.8 < min(ratios) and max(ratios) < 3,
          max_normSn_ucb_bc0=round(max(nob), 5),
          ucb_over_l2_range=f"[{min(ratios):.2f}, {max(ratios):.2f}]",
          paper="||S^n||_UCb <= 1.0092 for b = c = 0; UC_b/L^2 in [0.85, 2.96]")
    # V6: cube-root depth rule
    ok6 = True
    print("Cube-root depth rule m = ceil(2 tau^{-1/3}), eps = 0.3:")
    for name in ("phi1|eps=0.3", "drift|eps=0.3", "pois|eps=0.3"):
        rows, _ = run_case(name, kmain(name), "p13", [4, 8, 16, 32], backend, pool)
        errs = [r["ucb"] for r in rows]
        ok6 &= all(errs[i + 1] < errs[i] for i in range(3)) and errs[-1] < 1e-4 * errs[0]
        last = errs[-1]
        ref = PAPER_P13[name]
        ok6 &= abs(last / ref - 1) < 0.1
        print(f"  {name:15s} " + ", ".join(f"n={r['n']} (m={r['m']}): {r['ucb']:.2e}" for r in rows) +
              f"   (paper at n=32: {ref:.2g})", flush=True)
    check("V6_cube_root_rule_monotone", ok6, paper="1.1e-12 (drift), 6.3e-11 (phi1), 4.5e-8 (Poisson) at n = 32")
    return allrows


# ================================================================ --full: window check and first variation
def window_check(pool):
    print("Window check K versus K + 3 (ratio of UC_b errors), n = 8, 12, 16:")
    for name in ("cos|eps=0.3", "pois|eps=0.3", "phi1|eps=0.5", "drift|eps=0.5", "cos|eps=0.7"):
        K = kmain(name)
        a, _ = run_case(name, K, "p1", [8, 12, 16], "mp", pool)
        b, _ = run_case(name, K + 3, "p1", [8, 12, 16], "mp", pool)
        print(f"  {name:15s} K={K}: " + ", ".join(f"n={x['n']}: {y['ucb'] / x['ucb']:.3f}" for x, y in zip(a, b)),
              flush=True)


def fv_job(n):
    """First variation in eps of S(1/n)^n - e^{L} for the Poisson coefficient (untruncated), a0 = 1:
    entries e(xi0, eta) = hat(phi)_eta * m_eta(xi0) on |xi0| <= 90, |eta| <= 70."""
    mp.mp.dps = 40
    cs = cw(n)
    tau = mp.mpf(1) / n

    def entry(x0, x1):
        X0, X1 = x0 * x0, x1 * x1
        dS = mp.mpf(0)
        for j, c in enumerate(cs, 1):
            h = tau / j
            a, b = mp.e ** (-h * X0), mp.e ** (-h * X1)
            g = a * (b ** j - a ** j) / (b - a) if X0 != X1 else j * a * b ** (j - 1)
            dS += mp.mpf(c.numerator) / c.denominator * (-h * X0) * g
        dE = (-X0) * ((mp.e ** (-tau * X0) - mp.e ** (-tau * X1)) / (X1 - X0) if X1 != X0 else tau * mp.e ** (-tau * X0))
        A_, B_ = mp.e ** (-tau * X0), mp.e ** (-tau * X1)
        geo = (B_ ** n - A_ ** n) / (B_ - A_) if X0 != X1 else n * A_ ** (n - 1)
        return (dS - dE) * geo
    best, arg = 0.0, None
    for th in (0.0, 0.25, 0.5):
        for x0 in range(-90, 91):
            for eta in range(-70, 71):
                if eta == 0:
                    continue
                v = float(abs(entry(mp.mpf(x0 + th), mp.mpf(x0 + th + eta)))) * 0.5 ** (abs(eta) + 1)
                if v > best:
                    best, arg = v, (x0 + th, eta)
    return dict(n=n, max_entry=best, at_xi0_eta=arg)


def first_variation(pool):
    nl = [4, 6, 8, 10, 12, 16]
    fv = list((pool.map if pool else map)(fv_job, nl))
    for r in fv:
        print(f"  n={r['n']:2d}: worst entry {r['max_entry']:.2e} at (xi0, eta) = {r['at_xi0_eta']}")
    ns = np.array(nl, float)
    sl = float(np.polyfit(ns[2:], np.log([r["max_entry"] for r in fv])[2:], 1)[0])
    jumps = [abs(r["at_xi0_eta"][1]) for r in fv]
    check("V7_poisson_long_jumps", all(abs(r["at_xi0_eta"][1]) >= r["n"] for r in fv if r["n"] >= 8),
          jumps=jumps, slope=round(sl, 2), paper="|eta| = 7, 8, 13, 14, 20, 26 at n = 4..16, slope -1.56")


if __name__ == "__main__":
    check_V1()
    check_V2()
    check_V3()
    check_V4()
    if not FULL:
        check_rates("np", [2, 3, 4, 8])
    else:
        from multiprocessing import Pool
        with Pool(4) as pool:
            check_rates("mp", [1, 2, 3, 4, 6, 8, 10, 12, 16], pool)
            window_check(pool)
            first_variation(pool)
    ok = all(CHECKS.values())
    print(f"elapsed {time.time() - T0:.1f} s")
    print(f"all checks passed: {ok}")
    sys.exit(0 if ok else 1)
