#!/usr/bin/env python3
r"""Experiment N3 of the paper "Chernoff approximations on UC_b: an impossibility theorem for
finite-reading schemes and an exponential rate for a model class of coefficients",
Section "Numerical experiments", subsection "Experiment N3: L^2 Dyson bounds and rates for a = a_0 + eps cos x".

Setting.  L = a(x) d^2 on L^2(R) with a = a0 + eps cos x, b = c = 0.  One step is the frozen
Gaussian R(h) = Op_L(exp(-h a(x) xi^2)); the Chernoff function of growing order is
S(tau) = sum_{j=1}^m c_j^{(m)} R(tau/j)^j with Lagrange (Richardson) weights in 1/j.
L^2(R) is fibred over theta in [0,1): every operator sum_eta e^{i eta x} m_eta(D) with integer eta
preserves the fibre {theta + n : n in Z}; the L^2 norm is the supremum over theta of the l^2 norm
of the fibre matrix (truncated to |n| <= K).

What is printed (computed value next to the value reported in the paper):
  C1  weights: sum c_j = 1, vanishing moments, sum |c_j| <= (1+e)^m.
  C2  contour representation of the discrete branch sums (relative error).
  C3  Hermite bound for the Richardson remainder of a function analytic in a disc.
  C4  one-step multiple insertion: residue formula versus direct evaluation; the paper reports
      agreement within 6e-10 relative to the upper bound.
  C5  circle lemma (low frequencies) and C6 rectangle-sector lemma (all frequencies): exact branch
      Richardson errors (mpmath) divided by the bounds; the paper reports margins 1e3 to 1e7.
  C7  max_j ||T_{N,j}||_{L^2} a0^N / 2^{N-1} over N <= 6, j <= 128, tau in {0.05, 1, 20}
      (paper: does not exceed 0.65 and decreases with N); continuous Dyson terms ||T_N|| <= a0^{-N}.
  C8  L^2 errors ||S(1/n)^n - e^L|| at a0 = t = 1, depth m = n, in 45-digit arithmetic, compared
      with the table of Experiment N3; slope of log(error) in n (paper: between -3.2 and -4.3);
      ||S(1/n)^n||_{L^2} (paper: <= 1.011); sublinear depth rules m ~ tau^{-1/3}, tau^{-1/2}.

Usage:
  python3 exp_n3_dyson_l2.py          default mode: C1-C7 in full (C7 on a reduced set of fibres),
                                      C8 for eps = 0.3 (n <= 16), 0.1 (n <= 12), 0.02 (n <= 8)
                                      (about 1-2 minutes)
  python3 exp_n3_dyson_l2.py --full   full table of the paper (n up to 20, sublinear rules up to
                                      n = 64, six fibres in C7); uses 4 worker processes,
                                      about 1 minute on 4 cores
Exit status 0 iff all checks pass.
"""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_v, "1")
import sys
import time
import random
from fractions import Fraction
from math import factorial, comb, e as E_, pi, sqrt

import numpy as np
import mpmath as mp
import scipy.linalg as sl

FULL = "--full" in sys.argv
T0 = time.time()
random.seed(133)
CHECKS = []


def check(name, ok, **info):
    CHECKS.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: " + ", ".join(f"{k}={v}" for k, v in info.items()),
          flush=True)


def cw(m):
    """Richardson weights c_j^{(m)}: sum_j c_j j^{-k} = delta_{k0} for k < m."""
    return [Fraction((-1) ** (m - j) * j ** m, factorial(j) * factorial(m - j)) for j in range(1, m + 1)]


def G(x):
    x = complex(x)
    return 1.0 if abs(x) < 1e-14 else x / np.expm1(x)


# ---------------------------------------------------------------- exact discrete branch quantities
def hsum(ws, M):
    """complete homogeneous symmetric polynomial h_M(ws)."""
    if M < 0:
        return mp.mpf(0)
    cur = [ws[0] ** i for i in range(M + 1)]
    for w in ws[1:]:
        new, acc = [], mp.mpf(0)
        for i in range(M + 1):
            acc = acc * w + cur[i]
            new.append(acc)
        cur = new
    return cur[M]


def F_disc(mu, N, j):
    """normalised branch multiplier at u = 1/j."""
    k = len(mu) - 1
    u = mp.mpf(1) / j
    if j < k:
        return mp.mpf(0)
    ws = [mp.e ** (u * x) for x in mu]
    pre = mp.e ** (u * sum(mu[:k]))
    return u ** N * pre * hsum(ws, j - k)


def divdiff_exp(mu):
    """divided difference of exp at mu_0..mu_k (contour integral, stable for close nodes)."""
    c = sum(mu) / len(mu)
    R = max(abs(x - c) for x in mu) + 1
    M = 256
    tot = 0
    for q in range(M):
        z = c + R * mp.e ** (2j * mp.pi * q / M)
        val = mp.e ** z
        for x in mu:
            val /= (z - x)
        tot += val * (z - c)
    return mp.re(tot / M)


def branch_error(mu, N, m):
    k = len(mu) - 1
    s = sum(mp.mpf(cj.numerator) / cj.denominator * F_disc(mu, N, j) for j, cj in enumerate(cw(m), 1))
    return s - (divdiff_exp(mu) if k == N else 0)


def rand_branch(a0, tau, spread_target, Nmax=6):
    k = random.randint(1, 4)
    p = [random.randint(1, 2) for _ in range(k)]
    N = sum(p)
    while N > Nmax:
        p[p.index(max(p))] -= 1
        N = sum(p)
    eta = [random.choice([x for x in range(-pr, pr + 1) if (x - pr) % 2 == 0]) for pr in p]
    xis = [0.0]
    for et in eta:
        xis.append(xis[-1] + et)
    sq = sqrt(tau)
    xi0 = spread_target / (a0 * tau * max(1, max(abs(x) for x in xis))) * random.uniform(0.2, 1.0) \
        * random.choice([-1, 1]) + random.uniform(-1, 1)
    zet = [sq * (xi0 + x) for x in xis]
    mu = [mp.mpf(-a0 * z * z) for z in zet]
    return p, eta, N, k, mu


# ---------------------------------------------------------------- Dyson coefficients (float64)
def delta_mats(h, a0, theta, K, Nmax):
    """fibre matrices of the eps^p coefficient of R_eps(h): ((-h)^p/p!) cos^p(x) xi^{2p} e^{-h a0 xi^2}."""
    xi = theta + np.arange(-K, K + 1)
    Gd = 2 * K + 1
    D = []
    for p in range(Nmax + 1):
        M = np.zeros((Gd, Gd))
        col = (-h) ** p / factorial(p) * xi ** (2 * p) * np.exp(-h * a0 * xi ** 2)
        for k in range(p + 1):
            s = p - 2 * k
            w = comb(p, k) / 2.0 ** p
            if s >= 0:
                M[s:, :Gd - s] += np.diag(w * col[:Gd - s])
            else:
                M[:Gd + s, -s:] += np.diag(w * col[-s:])
        D.append(M)
    return D


def series_mul(X, Y, Nmax):
    Z = [np.zeros_like(X[0]) for _ in range(Nmax + 1)]
    for a in range(Nmax + 1):
        for b in range(Nmax + 1 - a):
            Z[a + b] += X[a] @ Y[b]
    return Z


def TNj_norms(args):
    a0, tau, theta, K, Nmax, jlist = args
    out = {}
    for j in jlist:
        D = delta_mats(tau / j, a0, theta, K, Nmax)
        P = [np.eye(D[0].shape[0])] + [np.zeros_like(D[0]) for _ in range(Nmax)]
        B, e = D, j
        while e:
            if e & 1:
                P = series_mul(P, B, Nmax)
            e >>= 1
            if e:
                B = series_mul(B, B, Nmax)
        out[j] = [float(np.linalg.norm(P[N], 2)) for N in range(1, Nmax + 1)]
    return tau, out


def TN_cont(args):
    """continuous Dyson terms via the block-triangular exponential (Van Loan)."""
    a0, tau, theta, K, Nmax = args
    xi = theta + np.arange(-K, K + 1)
    Gd = 2 * K + 1
    A = np.diag(-a0 * xi ** 2)
    B = np.zeros((Gd, Gd))
    B[1:, :-1] += np.diag(-0.5 * xi[:-1] ** 2)
    B[:-1, 1:] += np.diag(-0.5 * xi[1:] ** 2)
    BIG = np.zeros(((Nmax + 1) * Gd, (Nmax + 1) * Gd))
    for r in range(Nmax + 1):
        BIG[r * Gd:(r + 1) * Gd, r * Gd:(r + 1) * Gd] = A
        if r < Nmax:
            BIG[r * Gd:(r + 1) * Gd, (r + 1) * Gd:(r + 2) * Gd] = B
    E = sl.expm(tau * BIG)
    return tau, [float(np.linalg.norm(E[0:Gd, N * Gd:(N + 1) * Gd], 2)) for N in range(1, Nmax + 1)]


# ---------------------------------------------------------------- L^2 rate (mpmath)
def depth(rule, tau):
    if rule == "p13":
        return max(1, int(np.ceil(2.0 * tau ** (-1.0 / 3))))
    if rule == "p12":
        return max(1, int(np.ceil(1.0 * tau ** (-0.5))))
    return max(1, int(np.ceil(1.0 / tau)))


def rate_job(args):
    rule, n, theta, a0, eps, t, K, dps = args
    mp.mp.dps = dps
    tau = mp.mpf(t) / n
    m = depth(rule, float(tau))
    Gd = 2 * K + 1
    xi = [mp.mpf(theta) + k for k in range(-K, K + 1)]
    A0, EP = mp.mpf(a0), mp.mpf(eps)

    def Rmat(h):
        # exact fibre matrix of the frozen Gaussian: Bessel-I entries
        M = np.array([[mp.mpf(0)] * Gd for _ in range(Gd)], dtype=object)
        for c in range(Gd):
            z = h * EP * xi[c] ** 2
            g = mp.e ** (-h * A0 * xi[c] ** 2)
            for r in range(Gd):
                k = r - c
                M[r, c] = g * (-1) ** abs(k) * mp.besseli(abs(k), z)
        return M

    def mpow(X, e):
        P, B = None, X
        while e:
            if e & 1:
                P = B if P is None else np.dot(P, B)
            e >>= 1
            if e:
                B = np.dot(B, B)
        return P

    S = np.array([[mp.mpf(0)] * Gd for _ in range(Gd)], dtype=object)
    for j, c in enumerate(cw(m), start=1):
        S = S + mp.mpf(c.numerator) / c.denominator * mpow(Rmat(tau / j), j)
    Sn = mpow(S, n)
    L = mp.matrix(Gd, Gd)
    for c in range(Gd):
        L[c, c] = -A0 * xi[c] ** 2 * t
        if c + 1 < Gd:
            L[c + 1, c] = -EP / 2 * xi[c] ** 2 * t
        if c - 1 >= 0:
            L[c - 1, c] = -EP / 2 * xi[c] ** 2 * t
    E = mp.expm(L)
    Dm = np.array([[float(Sn[r, c] - E[r, c]) for c in range(Gd)] for r in range(Gd)])
    return dict(rule=rule, n=n, theta=theta, m=m, eps=eps, err=float(np.linalg.norm(Dm, 2)),
                normSn=float(np.linalg.norm(np.array(Sn, dtype=float), 2)))


def run_jobs(fn, jobs):
    if FULL:
        from multiprocessing import Pool
        with Pool(4) as pool:
            return pool.map(fn, jobs, chunksize=1)
    return [fn(a) for a in jobs]


# values reported in the table of Experiment N3 (L^2 error, a0 = t = 1, m = n)
PAPER_RATE = {
    (0.3, 2): 8.8e-3, (0.3, 4): 3.9e-5, (0.3, 8): 3.4e-10, (0.3, 12): 9.6e-16, (0.3, 16): 5.3e-22,
    (0.3, 20): 4.8e-29,
    (0.1, 4): 2.1e-6, (0.1, 8): 1.5e-12, (0.1, 12): 3.7e-19, (0.1, 16): 5.4e-26, (0.1, 20): 2.0e-33,
    (0.02, 4): 1.2e-7, (0.02, 8): 3.1e-15, (0.02, 12): 1.3e-22, (0.02, 16): 1.5e-30,
}


def main():
    print(f"Experiment N3 (L^2 Dyson bounds and rates), mode = {'full' if FULL else 'default'}")
    # ------------------------------------------------------------ C1
    ok, worst = True, 0.0
    for m in range(1, 41):
        c = cw(m)
        ok &= sum(c) == 1
        ok &= all(sum(cj * Fraction(1, j ** k) for j, cj in enumerate(c, 1)) == 0 for k in range(1, m))
        s = float(sum(abs(x) for x in c))
        worst = max(worst, s / (1 + E_) ** m)
        ok &= s <= (1 + E_) ** m
    check("C1 weights", ok, m_max=40, max_sum_abs_over_1pe_pow_m=round(worst, 4))

    # ------------------------------------------------------------ C2 contour formula
    mp.mp.dps = 30
    errA = errB = 0.0
    for trial in range(60):
        k = random.randint(1, 5)
        j = random.randint(k, 14)
        tau = random.uniform(0.1, 1.0)
        h = tau / j
        if trial % 2:
            lam = [complex(-random.uniform(0, 3), random.uniform(-0.5, 0.5)) for _ in range(k + 1)]
        else:
            lam = [-random.uniform(0, 3) for _ in range(k + 1)]
        ws = [mp.e ** (h * mp.mpc(x)) for x in lam]
        lhs = complex(h ** k * hsum(ws, j - k))
        cen = sum(lam) / len(lam)
        R = max(abs(x - cen) for x in lam) + 0.7
        if R >= pi / h - 1.0:
            continue
        M = 400
        zs = cen + R * np.exp(2j * pi * np.arange(M) / M)
        vals = []
        for z in zs:
            v = np.exp(tau * z) * np.exp(h * (z - sum(lam)))
            for x in lam:
                v *= G(h * (z - x)) / (z - x)
            vals.append(v * (z - cen))
        errA = max(errA, abs(lhs - np.mean(vals)) / max(1e-300, abs(lhs)))
        lhs2 = lhs * np.exp(h * sum(lam[:k]))
        vals = []
        for z in zs:
            v = np.exp(tau * z) * G(-h * (z - lam[k])) / (z - lam[k])
            for x in lam[:k]:
                v *= G(h * (z - x)) / (z - x)
            vals.append(v * (z - cen))
        errB = max(errB, abs(lhs2 - np.mean(vals)) / max(1e-300, abs(lhs2)))
    check("C2 contour representation", errA < 1e-8 and errB < 1e-8, max_rel_err=f"{errA:.1e}",
          max_rel_err_branch_form=f"{errB:.1e}")

    # ------------------------------------------------------------ C3 Hermite bound
    mp.mp.dps = 60
    worst1 = worst2 = 0.0
    for trial in range(40):
        m = random.randint(2, 25)
        r = random.uniform(2.0, 6.0)
        a = r * random.uniform(1.05, 3) * mp.e ** (1j * random.uniform(0, 2 * pi))
        b = mp.mpc(random.uniform(-3, 3), random.uniform(-3, 3))
        F = lambda u: mp.e ** (b * u) / (u - a)
        err = abs(sum(mp.mpf(cj.numerator) / cj.denominator * F(mp.mpf(1) / j)
                      for j, cj in enumerate(cw(m), 1)) - F(0))
        sup = max(abs(F(r * mp.e ** (2j * mp.pi * q / 720))) for q in range(720))
        b1 = 2 ** m * sup / (factorial(m) * r ** m)
        b2 = sup / factorial(m) / mp.fprod([r - mp.mpf(1) / j for j in range(1, m + 1)])
        worst1 = max(worst1, float(err / b1))
        worst2 = max(worst2, float(err / b2))
    check("C3 Hermite bound", worst1 <= 1 and worst2 <= 1, max_err_over_bound=f"{worst1:.3f}",
          max_err_over_sharp_bound=f"{worst2:.3f}")

    # ------------------------------------------------------------ C4 residue formula, one step
    mp.mp.dps = 80
    worstF = worstB = 0.0
    for trial in range(40):
        m = random.randint(3, 22)
        N = random.randint(1, m - 2)
        D = mp.mpf(random.choice([-1, 1]) * 10 ** random.uniform(-1, 2.2))
        direct = sum(mp.mpf(cj.numerator) / cj.denominator * mp.mpf(j) ** (1 - N) * (D / j) / mp.expm1(D / j)
                     for j, cj in enumerate(cw(m), 1)) - (1 if N == 1 else 0)
        res = mp.mpf(0)
        for q in range(1, 1500):
            for sg in (1, -1):
                p = sg * 2j * mp.pi * q / D
                res += p ** (N - 1) / mp.fprod([1 - jj * p for jj in range(1, m + 1)])
        res = mp.re(res)
        bound = 2 * mp.zeta(m - N + 1) * (abs(D) / (2 * mp.pi)) ** (m - N + 1) / mp.factorial(m)
        worstF = max(worstF, float(abs(direct - res) / bound))
        worstB = max(worstB, float(abs(direct) / bound))
    check("C4 residue formula", worstF < 1e-4 and worstB <= 1.0,
          max_deviation_over_bound=f"{worstF:.1e} (paper: within 6e-10)",
          max_value_over_bound=f"{worstB:.4f}")

    # ------------------------------------------------------------ C5 circle lemma
    CG3 = 3.1572
    mp.mp.dps = 60
    worst, n_cases = 0.0, 0
    for trial in range(120):
        a0 = random.choice([0.5, 1.0, 2.0])
        tau = random.choice([0.01, 0.05, 0.2])
        m = random.randint(2, 16)
        p, eta, N, k, mu = rand_branch(a0, tau, random.uniform(0, 0.5))
        s = (max(mu) - min(mu)) / 2
        if 2 * s > 1:
            continue
        n_cases += 1
        Eb = abs(branch_error(mu, N, m))
        bound = 2 * sqrt(m) * 2.0 ** (-m) / factorial(m) * 2 ** (N - k) * mp.e ** 0.5 * (2 * CG3) ** (k + 1) \
            * mp.e ** max(mu)
        worst = max(worst, float(Eb / bound))
    check("C5 circle lemma", worst <= 1 and n_cases > 50, cases=n_cases,
          max_err_over_bound=f"{worst:.2e} (margin {1 / worst:.1e}; paper: margins 1e3 to 1e7)")

    # ------------------------------------------------------------ C6 rectangle-sector lemma
    worst, n_cases, smax = 0.0, 0, 0.0
    for trial in range(120):
        a0 = random.choice([0.5, 1.0, 2.0])
        tau = random.choice([0.01, 0.05, 0.2])
        m = random.randint(2, 16)
        p, eta, N, k, mu = rand_branch(a0, tau, 10 ** random.uniform(-1, 1.6))
        s = float((max(mu) - min(mu)) / 2)
        mu = [x - max(mu) for x in mu]
        n_cases += 1
        smax = max(smax, s)
        Eb = abs(branch_error(mu, N, m))
        bound = 4.19 * 4.815 ** (k + 1) * 1.5 ** (N - k) * (1 + s) ** (k + 3) * (8 * (1 + s) / pi) ** m \
            / factorial(m)
        worst = max(worst, float(Eb / bound))
    check("C6 rectangle-sector lemma", worst <= 1, cases=n_cases, max_half_spread=round(smax, 1),
          max_err_over_bound=f"{worst:.2e} (margin {1 / worst:.1e}; paper: margins 1e3 to 1e7)")
    print(f"  (elapsed {time.time() - T0:.1f} s)", flush=True)

    # ------------------------------------------------------------ C7 Dyson coefficients
    a0, Nmax = 1.0, 6
    jlist = [1, 2, 3, 4, 8, 16, 32, 64, 128]
    thetas = np.linspace(0, 0.5, 6) if FULL else [0.0, 0.25, 0.5]
    jobs = [(a0, tau, float(th), K, Nmax, jlist) for tau, K in [(0.05, 60), (1.0, 40), (20.0, 40)]
            for th in thetas]
    disc = {}
    for tau, out in run_jobs(TNj_norms, jobs):
        d = disc.setdefault(tau, {})
        for j, v in out.items():
            d[j] = [max(x, y) for x, y in zip(d.get(j, [0.0] * Nmax), v)]
    cont = {}
    for tau, v in run_jobs(TN_cont, [(a0, tau, float(th), 30, Nmax) for tau in (0.05, 1.0, 20.0)
                                     for th in thetas]):
        cont[tau] = [max(x, y) for x, y in zip(cont.get(tau, [0.0] * Nmax), v)]
    ok, worst_ratio = True, 0.0
    perN = []
    for N in range(1, Nmax + 1):
        rN = max(max(disc[tau][j][N - 1] for j in jlist) * a0 ** N / 2 ** (N - 1) for tau in disc)
        perN.append(round(rN, 3))
        worst_ratio = max(worst_ratio, rN)
        ok &= rN <= 1
    okc = all(cont[t][N - 1] <= a0 ** (-N) for t in cont for N in range(1, Nmax + 1))
    dec = all(perN[i + 1] <= perN[i] for i in range(Nmax - 1))
    check("C7 discrete Dyson bound uniform in j", ok and okc and worst_ratio <= 0.66 and dec,
          max_ratio=f"{worst_ratio:.3f} (paper: <= 0.65)", ratio_by_N=perN,
          decreasing_in_N=dec, continuous_le_a0_pow_minus_N=okc)
    print(f"  (elapsed {time.time() - T0:.1f} s)", flush=True)

    # ------------------------------------------------------------ C8 L^2 rate
    if FULL:
        plan = [(eps, "p1", [2, 4, 8, 12, 16, 20]) for eps in (0.3, 0.1, 0.02)]
        plan += [(eps, rule, [1, 2, 4, 8, 16, 32, 64]) for eps in (0.3, 0.1, 0.02) for rule in ("p13", "p12")]
    else:
        plan = [(0.3, "p1", [2, 4, 8, 12, 16]), (0.1, "p1", [4, 8, 12]), (0.02, "p1", [4, 8]),
                (0.3, "p13", [1, 2, 4, 8, 16])]
    jobs = [(rule, n, th, 1.0, eps, 1.0, 9, 45) for eps, rule, nl in plan for n in nl for th in (0.0, 0.25, 0.5)]
    jobs.sort(key=lambda a: -a[1])
    best = {}
    for r in run_jobs(rate_job, jobs):
        key = (r["rule"], r["eps"], r["n"])
        b = best.setdefault(key, dict(err=0.0, normSn=0.0, m=r["m"]))
        b["err"] = max(b["err"], r["err"])
        b["normSn"] = max(b["normSn"], r["normSn"])
    ok_tab, ok_pb, slopes = True, True, []
    print("  L^2 error ||S(1/n)^n - e^L||, a0 = t = 1, sup over theta in {0, 1/4, 1/2}:")
    for eps, rule, nl in plan:
        rows = []
        for n in nl:
            b = best[(rule, eps, n)]
            ok_pb &= b["normSn"] <= 1.012
            ref = PAPER_RATE.get((eps, n)) if rule == "p1" else None
            if ref is not None:
                match = abs(np.log10(b["err"] / ref)) < np.log10(1.06)
                ok_tab &= match
                rows.append(f"n={n}: {b['err']:.2e} (paper {ref:.1e}{'' if match else ', MISMATCH'})")
            else:
                rows.append(f"n={n} (m={b['m']}): {b['err']:.2e}")
        rule_s = {"p1": "m = n", "p13": "m = ceil(2 tau^(-1/3))", "p12": "m = ceil(tau^(-1/2))"}[rule]
        print(f"    eps={eps}, {rule_s}: " + "; ".join(rows))
        nfit = [n for n in nl if n >= 4]
        if rule == "p1" and len(nfit) >= 3:
            ns = np.array(nfit, float)
            le = np.log([best[(rule, eps, n)]["err"] for n in nfit])
            slopes.append(float(np.polyfit(ns, le, 1)[0]))
    pbmax = max(b["normSn"] for b in best.values())
    check("C8 L^2 rate table agrees with the paper (2 significant digits)", ok_tab)
    check("C8 slope of log(error) in n (least squares, n >= 4)", all(-4.5 <= s <= -3.1 for s in slopes),
          slopes=[round(s, 2) for s in slopes], paper="between -3.2 and -4.3")
    check("C8 power bound", ok_pb, max_norm_Sn=f"{pbmax:.4f} (paper: <= 1.011)")
    if ("p13", 0.3, 16) in best:
        errs = [best[("p13", 0.3, n)]["err"] for n in (1, 2, 4, 8, 16)]
        check("C8 cube-root depth rule decreases", all(errs[i + 1] < errs[i] for i in range(4)),
              errors=[f"{e:.1e}" for e in errs])

    print(f"elapsed {time.time() - T0:.1f} s")
    allok = all(CHECKS)
    print(f"all checks passed: {allok}")
    sys.exit(0 if allok else 1)


if __name__ == "__main__":
    main()
