#!/usr/bin/env python3
"""Experiment N1: growing order inside one step, stability and rate.

Reproduces Experiment N1 ("growing order inside one step, stability and rate") of the paper
"Chernoff approximations on UC_b: an impossibility theorem for finite-reading schemes and an
exponential rate for a model class of coefficients", Section "Numerical
experiments" (the symbol suprema are also quoted in the section on necessary conditions).

In-step Richardson family  S(tau) = sum_{j=1}^m c_j^{(m)} R(tau/j)^j  with m = m(tau), where c^{(m)}
are Lagrange weights at 0 in the variable 1/j (in 1/j^2 for the centred-difference lattice base).
Bases R for L = a d^2 + b d + c:
  SH  Remizov's shift: R(h)f = f(x+2 sqrt(ah))/4 + f(x-2 sqrt(ah))/4 + f(x+2bh)/2 + h c f (atomic kernel);
  KD  Koudjinan's centred-difference exponential R(h) = exp(h A_h) (lattice kernel);
  FG  frozen Gaussian R(h)f(x) = e^{h c(x)} E f(x + b(x) h + sqrt(2 a(x) h) Z) (absolutely continuous kernel).
Constant coefficients: exact Fourier symbols.  Variable coefficients (2*pi-periodic, the strongly
varying triple a = 1 + 0.8 cos 2x, b = sin 3x, c = 0.5 cos x - 0.5, t = 1): FG is a row-normalised
positive grid kernel, SH uses piecewise linear interpolation, KD Fourier multipliers; the reference
e^{tL} is Fourier collocation + scipy.linalg.expm.  Norms are matrix infinity norms (discrete UC_b).

Printed (computed value next to the value reported in the paper):
  1. exactness of the weights and the growth of sum_j |c_j^{(m)}|;
  2. sup_xi |sigma_tau(xi)| for SH (m = 2..10) and KD (m = 2..6), constant coefficients;
  3. SH with variable coefficients: spectral radii at G = 256, 512, 1024 (m = 2, n = 32) and
     ||S^32||_inf for m = 2, 3; KD spectral radii for m >= 3 when the grid resolves xi = 3 pi / tau;
  4. FG: sup_{k<=n} ||S(tau)^k||_inf, negative mass of the kernel of S, sup-norm error for
     f = e^{sin x} with m = n (n = 2, 4, 6, 8, 12) and the operator-norm error (n = 2, 4, 8, 12, 16);
  5. the round-off floor eps_mach * sum_j |c_j| and the work-precision points W = n m (m+1)/2.
  --full additionally: all depth rules for the mild and strong cases (n <= 32, m <= 16), the stability
  bound over all runs, grid refinement G = 512/1024/2048, the complete work-precision scan, and the
  empirical convergence orders for coefficients of reduced regularity.

Usage:
  python3 exp_n1_growing_order.py          default mode (about 1 minute on a laptop)
  python3 exp_n1_growing_order.py --full   complete experiment (tens of minutes)
Requires numpy, scipy, mpmath.  Exit status 0 iff all checks pass.
"""
import sys
import time
from fractions import Fraction
from math import factorial

import numpy as np
import scipy.linalg as sl
import mpmath as mp

FULL = "--full" in sys.argv
T0 = time.time()
CHECKS = []


def check(name, ok, info=""):
    CHECKS.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  {info}" if info else ""), flush=True)


def stamp():
    print(f"  ({time.time() - T0:.0f} s)", flush=True)


# ------------------------------------------------------------------ weights
def fullw_exact(m):
    return [Fraction((-1) ** (m - j) * j ** m, factorial(j) * factorial(m - j)) for j in range(1, m + 1)]


def evenw_exact(m):
    return [Fraction((-1) ** (m - j) * 2 * j ** (2 * m), factorial(m - j) * factorial(m + j)) for j in range(1, m + 1)]


def fullw(m):
    return np.array([float(x) for x in fullw_exact(m)])


def evenw(m):
    return np.array([float(x) for x in evenw_exact(m)])


# ------------------------------------------------------------------ coefficient classes
def wlog(y):
    return 1.0 / (1.0 - np.log(np.abs(np.sin(y)) + 1e-300))


COEF = {
    "mild": dict(A=lambda y: 1 + 0.4 * np.cos(y), B=lambda y: 0.5 * np.sin(y), C=lambda y: 0.2 * np.cos(2 * y) - 0.2,
                 t=0.5, a0=0.6, kind="analytic"),
    "strong": dict(A=lambda y: 1 + 0.8 * np.cos(2 * y), B=lambda y: np.sin(3 * y), C=lambda y: 0.5 * np.cos(y) - 0.5,
                   t=1.0, a0=0.2, kind="analytic"),
    "holder": dict(A=lambda y: 1 + 0.3 * np.abs(np.sin(y)) ** 0.3,
                   B=lambda y: 0.5 * np.sign(np.cos(y)) * np.abs(np.cos(y)) ** 0.5,
                   C=lambda y: 0.5 * np.cos(y) - 0.5, t=0.5, a0=1.0, kind="Hoelder (a: 0.3, b: 0.5)"),
    "cinf": dict(A=lambda y: 1 + 0.6 * np.cos(y) * np.exp(-0.5 / np.maximum(np.sin(y) ** 2, 1e-300)),
                 B=lambda y: 0.8 * np.exp(-0.5 / np.maximum(np.sin(y - 1.0) ** 2, 1e-300)),
                 C=lambda y: 0.5 * np.cos(y) - 0.5, t=0.5, a0=0.4, kind="C^infinity, not analytic"),
    "holder2": dict(A=lambda y: 1 + 0.3 * np.abs(np.sin(y)) ** 2.3, B=lambda y: 0.5 * np.sin(y),
                    C=lambda y: 0.5 * np.cos(y) - 0.5, t=0.5, a0=1.0, kind="C^{2,0.3} (a only)"),
    "holderS": dict(A=lambda y: 1 + 0.8 * np.abs(np.sin(y)) ** 0.3, B=lambda y: 0.5 * np.sin(y),
                    C=lambda y: 0.5 * np.cos(y) - 0.5, t=0.5, a0=1.0, kind="Hoelder-0.3 (a only)"),
}
F1 = lambda y: np.exp(np.sin(y))     # test function f(x) = e^{sin x}


def grid(G, P=1):
    return 2 * np.pi * P * np.arange(G) / G


def Lspec(cf, G):
    """Fourier collocation matrix of L = a d^2 + b d + c on G points (period 2 pi)."""
    x = grid(G)
    k = np.fft.fftfreq(G, 1.0 / G)
    E = np.fft.fft(np.eye(G), axis=0)
    D = np.real(np.fft.ifft(E * (1j * k * (np.abs(k) < G / 2))[:, None], axis=0))
    D2 = np.real(np.fft.ifft(E * (-k ** 2)[:, None], axis=0))
    return cf["A"](x)[:, None] * D2 + cf["B"](x)[:, None] * D + np.diag(cf["C"](x))


def FG(cf, G, h):
    """Frozen Gaussian step on the grid (positive kernel, rows renormalised to mass one)."""
    x = grid(G)
    Lp = 2 * np.pi
    a, b, c = cf["A"](x), cf["B"](x), cf["C"](x)
    d = x[None, :] - (x + b * h)[:, None]
    d = (d + Lp / 2) % Lp - Lp / 2
    var = 2 * a * h
    K = np.zeros((G, G))
    for p in (-1, 0, 1):
        K += np.exp(-(d + Lp * p) ** 2 / (2 * var[:, None]))
    K /= K.sum(1, keepdims=True)
    return K * np.exp(h * c)[:, None]


def fg_resolved(cf, G, h):
    """Trapezoid rule for the Gaussian is spectrally accurate when sqrt(2 a0 h) >= 2.5 dx."""
    return np.sqrt(2 * cf["a0"] * h) >= 2.5 * 2 * np.pi / G


def linterp(G, y):
    Lp = 2 * np.pi
    dx = Lp / G
    s = (y % Lp) / dx
    i0 = np.floor(s).astype(int)
    w = s - i0
    M = np.zeros((G, G))
    r = np.arange(G)
    np.add.at(M, (r, i0 % G), 1 - w)
    np.add.at(M, (r, (i0 + 1) % G), w)
    return M


def SH(cf, G, h):
    x = grid(G)
    a, b, c = cf["A"](x), cf["B"](x), cf["C"](x)
    return (0.25 * linterp(G, x + 2 * np.sqrt(a * h)) + 0.25 * linterp(G, x - 2 * np.sqrt(a * h))
            + 0.5 * linterp(G, x + 2 * b * h) + np.diag(h * c))


def KDgen(cf, G, h):
    """Generator A_h of Koudjinan's scheme on the trigonometric grid."""
    x = grid(G)
    k = np.fft.fftfreq(G, 1.0 / G)
    E = np.fft.fft(np.eye(G), axis=0)
    Dh = np.real(np.fft.ifft(E * (1j * np.sin(k * h) / h * (np.abs(k) < G / 2))[:, None], axis=0))

    def deriv(v):
        return np.real(np.fft.ifft(1j * k * (np.abs(k) < G / 2) * np.fft.fft(v)))
    al, bb, cc = cf["A"](x), cf["B"](x), cf["C"](x)
    phi = bb - deriv(al)
    p0 = cc - 0.5 * deriv(phi)
    return Dh @ np.diag(al) @ Dh + 0.5 * (np.diag(phi) @ Dh + Dh @ np.diag(phi)) + np.diag(p0)


def instep(base_power, m, weights):
    S = None
    for j, w in zip(range(1, m + 1), weights):
        Mj = base_power(j)
        S = w * Mj if S is None else S + w * Mj
    return S


def ninf(M):
    return float(np.abs(M).sum(1).max())


def profile(S, n):
    """norms ||S^k||_inf for k = 1..n, and S^n."""
    P = np.eye(S.shape[0])
    prof = []
    for _ in range(n):
        P = S @ P
        prof.append(ninf(P))
    return max([1.0] + prof), prof, P


def neg_mass(M):
    return float(np.where(M < 0, -M, 0).sum(1).max())


class FGFamily:
    """Stores R(tau/j)^j for one coefficient set and grid."""
    def __init__(self, cf, G):
        self.cf, self.G, self.store = cf, G, {}

    def power(self, tau, j):
        key = (round(tau, 14), j)
        if key not in self.store:
            self.store[key] = np.linalg.matrix_power(FG(self.cf, self.G, tau / j), j)
        return self.store[key]

    def S(self, tau, m):
        return instep(lambda j: self.power(tau, j), m, fullw(m))

    def clear(self):
        self.store = {}


def reference_f1(name, Gref):
    cf = COEF[name]
    return sl.expm(cf["t"] * Lspec(cf, Gref)) @ F1(grid(Gref))


LAWS = {"m=1": lambda n: 1, "m=2": lambda n: 2, "m=4": lambda n: 4, "m=8": lambda n: 8,
        "m=ceil(n/2)": lambda n: max(1, -(-n // 2)), "m=n": lambda n: n, "m=2n": lambda n: 2 * n}
MCAP = 16   # float64 cancellation floor ~ eps * sum|c_j| (sum|c_j| = 6.7e7 at m = 16)


def fg_error_run(name, G, ns, laws, Gref=256):
    """sup-norm error for f = e^{sin x}, stability profile and negative mass for the given depth rules."""
    cf = COEF[name]
    t = cf["t"]
    u1 = reference_f1(name, Gref)
    st = G // Gref
    x = grid(G)
    fam = FGFamily(cf, G)
    rows = []
    for law in laws:
        for n in ns:
            m0 = LAWS[law](n)
            m = min(m0, MCAP)
            tau = t / n
            if not fg_resolved(cf, G, tau / m):
                continue
            S = fam.S(tau, m)
            mx, prof, P = profile(S, n)
            e1 = float(np.max(np.abs((P @ F1(x))[::st] - u1)))
            rows.append({"law": law, "n": n, "m": m, "W": n * m * (m + 1) // 2, "sup_k_norm": mx,
                         "neg_mass_S": neg_mass(S), "err_f1": e1})
        fam.clear()
    return rows


def fmt(v):
    return f"{v:.1e}"


# ==================================================================== 1. weights
ok = True
sums = {}
for m in range(1, 21):
    c, e = fullw_exact(m), evenw_exact(m)
    ok = ok and sum(c) == 1 and all(sum(cj * Fraction(1, j ** r) for j, cj in enumerate(c, 1)) == 0 for r in range(1, m))
    ok = ok and sum(e) == 1 and all(sum(ej * Fraction(1, j ** (2 * r)) for j, ej in enumerate(e, 1)) == 0
                                    for r in range(1, m))
    sums[m] = float(sum(abs(x) for x in c))
check("Lagrange weights exact (m <= 20, in 1/j and in 1/j^2)", ok)
print("  sum_j |c_j^(m)| for m = 4, 8, 12, 16: " + ", ".join(f"{sums[m]:.3g}" for m in (4, 8, 12, 16))
      + f";  growth per unit m (m = 12..16): {(sums[16] / sums[12]) ** 0.25:.2f}  (paper: ~3.5^m)")

# ==================================================================== 2. constant-coefficient symbols
# a = 1, b = c = 0.  SH: sigma = sum c_j cos^{2j}(sqrt(theta/j)), theta = tau xi^2 (independent of tau);
# KD: sigma = sum c_j exp(-(j^2/tau) sin^2(u/j)), u = tau xi.  |sigma| <= ||S||_{UC_b}, so
# sup|sigma| > 1 forces ||S(tau)^k||_{UC_b} >= sup|sigma|^k.
th = np.linspace(0, 1500, 1_500_001)
mp.mp.dps = 30
PAPER_SH = {2: 2.00, 3: 4.93, 4: 13.4, 5: 43, 6: 142, 8: 1243, 10: 12670}
sh_sup = {}
ok = True
for m in range(1, 11):
    w = fullw_exact(m)
    s = sum(float(w[j - 1]) * np.cos(np.sqrt(th / j)) ** (2 * j) for j in range(1, m + 1))
    i = int(np.argmax(np.abs(s)))
    smp = sum(mp.mpf(x.numerator) / x.denominator * mp.cos(mp.sqrt(mp.mpf(th[i]) / j)) ** (2 * j)
              for j, x in zip(range(1, m + 1), w))
    sh_sup[m] = float(abs(s[i]))
    ok = ok and abs(float(abs(smp)) - sh_sup[m]) < 1e-9 * max(1, sh_sup[m])
print("  SH, sup|sigma| (theta <= 1500):  " +
      ", ".join(f"m={m}: {sh_sup[m]:.3g} (paper {PAPER_SH[m]})" for m in PAPER_SH))
PAPER_KD = {2: 1, 3: 2.07, 4: 3.60, 5: 6.85, 6: 13.2}
kd_sup = {}
for tau in (0.05, 0.01):
    u = np.linspace(0, 80 * np.pi, 800_001)
    for m in range(2, 7):
        w = evenw(m)
        s = sum(w[j - 1] * np.exp(-(j ** 2 / tau) * np.sin(u / j) ** 2) for j in range(1, m + 1))
        kd_sup[(tau, m)] = float(np.abs(s).max())
print("  KD, sup|sigma| (tau = 0.05):     " +
      ", ".join(f"m={m}: {kd_sup[(0.05, m)]:.3g} (paper {PAPER_KD[m]})" for m in PAPER_KD))
ok = ok and abs(sh_sup[1] - 1) < 1e-12
ok = ok and all(abs(sh_sup[m] / PAPER_SH[m] - 1) < 0.02 for m in PAPER_SH)
ok = ok and all(abs(kd_sup[(tau, m)] / PAPER_KD[m] - 1) < 0.02 for tau in (0.05, 0.01) for m in PAPER_KD)
check("constant coefficients: SH unstable for every m >= 2, KD for every m >= 3, values match the paper", ok)
stamp()

# ==================================================================== 3. SH and KD with variable coefficients
cf = COEF["strong"]
rho_sh = {}
nrm_sh = {}
for G in (256, 512, 1024):
    for m in (2, 3):
        n = 32
        tau = cf["t"] / n
        S = instep(lambda j: np.linalg.matrix_power(SH(cf, G, tau / j), j), m, fullw(m))
        _, prof, _ = profile(S, n)
        nrm_sh[(G, m)] = prof[-1]
        if m == 2:
            rho_sh[G] = float(max(abs(np.linalg.eigvals(S))))
print("  SH, m = 2, n = 32: spectral radius at G = 256, 512, 1024: "
      + ", ".join(f"{rho_sh[G]:.2f}" for G in (256, 512, 1024)) + "  (paper: 1.37, 1.45, 1.47)")
print("  SH, ||S^32||_inf, m = 2: " + ", ".join(f"G={G}: {nrm_sh[(G, 2)]:.1e}" for G in (256, 512, 1024))
      + "  (paper: ~5e5)")
print("  SH, ||S^32||_inf, m = 3: " + ", ".join(f"G={G}: {nrm_sh[(G, 3)]:.1e}" for G in (256, 512, 1024))
      + "  (paper: ~1e16)")
check("SH variable coefficients: spectral radii 1.37/1.45/1.47 and blow-up of ||S^32||",
      all(abs(rho_sh[G] - p) < 0.006 for G, p in ((256, 1.37), (512, 1.45), (1024, 1.47)))
      and 1e5 < nrm_sh[(1024, 2)] < 2e6 and nrm_sh[(1024, 3)] > 1e15)

kd_rows = []
for G in ((128, 256, 512) if FULL else (128, 256)):
    for m in (3, 4):
        for n in (4, 8, 16):
            tau = cf["t"] / n
            S = instep(lambda j: sl.expm(tau * KDgen(cf, G, tau / j)), m, evenw(m))
            kd_rows.append((G, m, n, float(max(abs(np.linalg.eigvals(S)))), bool(3 * np.pi / tau < G / 2)))
res_rho = [r[3] for r in kd_rows if r[4]]
unres_rho = [r[3] for r in kd_rows if not r[4]]
print(f"  KD, m >= 3, spectral radius when 3 pi/tau is resolved: {min(res_rho):.2f} .. {max(res_rho):.2f}"
      f"  (paper: 1.9 - 3.6); unresolved: max {max(unres_rho):.2f}")
check("KD variable coefficients: rho in about 1.9 - 3.6 once the grid resolves xi = 3 pi / tau",
      min(res_rho) > 1.85 and max(res_rho) < 3.7 and max(unres_rho) < 1.5)
stamp()

# ==================================================================== 4. FG: stability and rates (strong case)
G = 512
rows = fg_error_run("strong", G, (2, 4, 6, 8, 12), ["m=n"])
PAPER_F = {2: 8.9e-2, 4: 4.1e-3, 6: 1.6e-4, 8: 8.2e-6, 12: 6.1e-9}
errs = {r["n"]: r["err_f1"] for r in rows}
print("  FG, m = n, sup-norm error for f = e^{sin x}: "
      + ", ".join(f"n={n}: {fmt(errs[n])} (paper {fmt(p)})" for n, p in PAPER_F.items()))
check("FG convergence for f = e^{sin x} matches the paper to 2 significant digits",
      all(abs(errs[n] / p - 1) < 0.07 for n, p in PAPER_F.items()))
supk = max(r["sup_k_norm"] for r in rows)
negm = max(r["neg_mass_S"] for r in rows)

E = sl.expm(cf["t"] * Lspec(cf, G))
fam = FGFamily(cf, G)
PAPER_OP = {2: 2.1e-1, 4: 3.0e-2, 8: 4.3e-4, 12: 2.5e-6, 16: 1.1e-7}
op = {}
for n in PAPER_OP:
    S = fam.S(cf["t"] / n, n)
    mx, prof, P = profile(S, n)
    supk = max(supk, mx)
    negm = max(negm, neg_mass(S))
    op[n] = ninf(P - E)
    fam.clear()
print("  FG, m = n, operator norm ||S(t/n)^n - e^{tL}||_inf: "
      + ", ".join(f"n={n}: {fmt(op[n])} (paper {fmt(p)})" for n, p in PAPER_OP.items()))
# n = 16 (m = 16) lies at the float64 cancellation floor eps * sum|c_j| * n: the last digit depends on
# the BLAS rounding order, so it is compared within a factor 1.5 only.
check("FG operator-norm error matches the paper (2 digits for n <= 12; n = 16 is round-off dominated)",
      all(abs(op[n] / p - 1) < 0.07 for n, p in PAPER_OP.items() if n <= 12) and 1 / 1.5 < op[16] / 1.1e-7 < 1.5)
print(f"  FG, sup_k ||S^k||_inf over these runs: {supk:.4f}; negative mass of S: {negm:.3f}"
      "  (paper over 155 runs: <= 1.032, <= 0.04)")
check("FG stability: sup_k ||S^k||_inf <= 1.032 and negative mass <= 0.04", supk <= 1.0325 and negm <= 0.04)
stamp()

# ==================================================================== 5. round-off floor and work precision
print("  round-off floor eps_mach * sum|c_j| at m = 12, 16: "
      + ", ".join(f"{2.2e-16 * sums[m]:.1e}" for m in (12, 16)) + "  (paper: 1e-9 to 2e-7 once m >= 12)")
wp = fg_error_run("strong", G, (24,), ["m=ceil(n/2)"])
wp_pts = {300: (8, errs[8]), 1000: (12, errs[12]), 3000: (24, wp[0]["err_f1"])}
print("  work precision (best points of the paper's scan): "
      f"W = {8 * 36} (m = n = 8): {fmt(errs[8])} (paper W<=300: 8e-6); "
      f"W = {12 * 78} (m = n = 12): {fmt(errs[12])} (paper W<=1000: 6e-9); "
      f"W = {wp[0]['W']} (n = 24, m = 12): {fmt(wp[0]['err_f1'])} (paper W<=3000: 8e-10)")
# the W <= 3000 point (m = 12, n = 24) is at the round-off floor (sum|c_j| = 4.6e5): compared within a factor 2
check("work-precision points reproduce 8e-6, 6e-9 (2 digits) and 8e-10 (round-off dominated, factor 2)",
      abs(errs[8] / 8.2e-6 - 1) < 0.1 and abs(errs[12] / 6.1e-9 - 1) < 0.1 and 0.5 < wp[0]["err_f1"] / 7.6e-10 < 2)
stamp()

# ==================================================================== --full: complete scans
if FULL:
    ns = (1, 2, 3, 4, 6, 8, 12, 16, 24, 32)
    allrows = {}
    for name in ("mild", "strong"):
        allrows[name] = fg_error_run(name, 512, ns, list(LAWS))
        print(f"  all depth rules done for {name}", flush=True)
    sup_all = max(r["sup_k_norm"] for v in allrows.values() for r in v)
    neg_all = max(r["neg_mass_S"] for v in allrows.values() for r in v)
    nruns = sum(len(v) for v in allrows.values())
    print(f"  stability over {nruns} runs (mild, strong, G = 512): sup_k ||S^k|| = {sup_all:.4f}, "
          f"negative mass <= {neg_all:.3f}  (paper: <= 1.032 over 155 runs incl. refinement, <= 0.04)")
    check("FG stability over all depth rules", sup_all <= 1.0325 and neg_all <= 0.04)
    for budget, paper in ((300, 8e-6), (1000, 6e-9), (3000, 8e-10)):
        best = min(r["err_f1"] for r in allrows["strong"] if r["W"] <= budget)
        print(f"  best error with W <= {budget}: {fmt(best)} (paper {fmt(paper)})")
        check(f"work precision W <= {budget}", 0.5 < best / paper < 2)
    # grid refinement
    ref = {}
    for Gr in (512, 1024, 2048):
        for r in fg_error_run("strong", Gr, (2, 4, 8, 12), ["m=2", "m=n"]):
            ref.setdefault((r["law"], r["n"]), {})[Gr] = r["err_f1"]
    okr = all(max(v.values()) / min(v.values()) < 1.05 or max(v.values()) < 1e-10 for v in ref.values() if len(v) == 3)
    check("FG errors agree under refinement G = 512/1024/2048 (within 5%)", okr)
    # reduced regularity: observed orders at fixed m (reference: collocation 1024/2048/4096, extrapolated in G)
    for name in ("cinf", "holder2", "holderS", "holder"):
        cfr = COEF[name]
        R = {Gr: sl.expm(cfr["t"] * Lspec(cfr, Gr)) @ F1(grid(Gr)) for Gr in (1024, 2048, 4096)}
        d1 = float(np.max(np.abs(R[2048][::2] - R[1024])))
        d2 = float(np.max(np.abs(R[4096][::2] - R[2048])))
        p = float(np.log2(d1 / d2)) if d2 > 0 else 99.0
        if 0.5 < p < 20:
            refv, rerr = R[4096][::2] + (R[4096][::2] - R[2048]) / (2 ** p - 1), d2 / (2 ** p - 1)
        else:
            refv, rerr = R[4096][::2], d2
        Gc = 2048
        x = grid(Gc)
        famr = FGFamily(cfr, Gc)
        orders = {}
        for law in ("m=1", "m=2", "m=4", "m=8"):
            pts = []
            for n in (1, 2, 3, 4, 6, 8, 12, 16):
                m = LAWS[law](n)
                tau = cfr["t"] / n
                if not fg_resolved(cfr, Gc, tau / m):
                    continue
                v = np.linalg.matrix_power(famr.S(tau, m), n) @ F1(x)
                e = float(np.max(np.abs(v - refv)))
                if e > max(5 * rerr, 1e-12):
                    pts.append((n, e))
            famr.clear()
            orders[law] = (float(np.log(pts[-2][1] / pts[-1][1]) / np.log(pts[-1][0] / pts[-2][0]))
                           if len(pts) >= 2 else None)
        print(f"  {cfr['kind']:28s} observed orders: "
              + ", ".join(f"{k}: {('%.2f' % v) if v is not None else '-'}" for k, v in orders.items()))
    print("  (paper: order ~ m for analytic coefficients, ~2 for C^{2,0.3}, ~1 for Hoelder-0.3 or merely continuous)")

ALL = all(CHECKS)
print(f"\nruntime {time.time() - T0:.1f} s")
print(f"all checks passed: {ALL}")
sys.exit(0 if ALL else 1)
