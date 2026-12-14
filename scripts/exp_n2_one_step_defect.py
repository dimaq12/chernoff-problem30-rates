#!/usr/bin/env python3
"""Experiment N2: the one-step defect and half-order scaling.

Reproduces Experiment N2 ("the one-step defect and half-order scaling") of the paper
"Chernoff approximations on UC_b: an impossibility theorem for finite-reading schemes and an
exponential rate for a model class of coefficients", Section "Numerical
experiments", together with the j-step ratio quoted in the remarks after the half-order theorem
(Theorem "sqrt-h": lim h^{-1/2} ||R(h) - e^{hL}|| = (1 + 4e^{-3/2})/(2 sqrt(pi)) sup|a'|/sqrt(a)).

Chernoff function: the frozen Gaussian (Euler-Maruyama) step
    R(h) f(x) = e^{h c(x)} E f(x + b(x) h + sqrt(2 a(x) h) Z),   Z ~ N(0, 1),
and its in-step Richardson combination S_m(tau) = sum_{j<=m} c_j^{(m)} R(tau/j)^j.
Coefficients are 2*pi-periodic (a closed subspace of UC_b(R) with the same sup norm).
Discretisation: R(h) is the Gaussian kernel sampled on a uniform grid of G points with rows
renormalised to mass one; e^{hL} is computed by Fourier collocation and scipy.linalg.expm.
Operator norms are the matrix infinity norms (max row sum), i.e. the discrete UC_b norm.

Printed:
  1. exactness of the Richardson weights;
  2. closed form and bounds for the Richardson remainder rho_m of G(x) = x/(e^x - 1);
  3. the table of N2: small-h slope and h^{-1/2} * error for five classes of a, against the
     constant of the half-order theorem; constant coefficients (error <= 1.3e-10);
  4. the j-step law j * err / (sqrt(tau) * prediction) in [0.98, 1.03] for j = 1, 2, 4, 8;
  5. the per-order exponent theta_m / m in [0.40, 0.54] (tau = 0.05 -> 0.1, m <= 6);
  6. fits e_m ~ A Gamma^m (m!)^(beta-1) at fixed tau: beta - 1 in [0.15, 0.56] on long windows,
     0.7 - 1.1 on short windows at small amplitude;
  7. the linearised (first-variation) error through the exact multiplier formula, validated
     against finite differences.

Usage:
  python3 exp_n2_one_step_defect.py          default mode (about 1-2 minutes on a laptop)
  python3 exp_n2_one_step_defect.py --full   adds the G = 1024 grid for the local-error ladder,
                                             all five values of tau for the beta fits, G = 1024 for
                                             the Richardson errors with grid-agreement checks, and the
                                             linearised error for m <= 30 at four values of tau
                                             (several minutes)
The values of the N2 table are taken at G = 2048 in both modes.
Requires numpy, scipy, mpmath.  Exit status 0 iff all checks pass.
"""
import sys
import time
from fractions import Fraction
from math import factorial, lgamma

import numpy as np
import scipy.linalg as sl
import mpmath as mp

FULL = "--full" in sys.argv
T0 = time.time()
CHECKS = []


def check(name, ok, info=""):
    CHECKS.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  {info}" if info else ""), flush=True)


# ------------------------------------------------------------------ weights
def cw(m):
    """Order-1 Richardson weights at nodes 1..m (Lagrange weights at 0 in the variable 1/j), exact."""
    return [Fraction((-1) ** (m - j) * j ** m, factorial(j) * factorial(m - j)) for j in range(1, m + 1)]


# ------------------------------------------------------------------ coefficient classes
def wlog(y):
    return 1.0 / (1.0 - np.log(np.abs(np.sin(y)) + 1e-300))


R_POI = 0.5
POI = lambda y: (1 - R_POI ** 2) / (1 - 2 * R_POI * np.cos(y) + R_POI ** 2)   # Poisson kernel, hat = r^|k|
Z0 = lambda y: 0 * y
# name: (a, b, c, min a, description)
CL = {
    "const": (lambda y: 1 + 0 * y, lambda y: 0.3 + 0 * y, lambda y: -0.2 + 0 * y, 1.0, "constant"),
    "strong": (lambda y: 1 + 0.8 * np.cos(2 * y), lambda y: np.sin(3 * y), lambda y: 0.5 * np.cos(y) - 0.5, 0.2,
               "strong (a = 1 + 0.8 cos 2x)"),
    "mild": (lambda y: 1 + 0.4 * np.cos(y), lambda y: 0.5 * np.sin(y), lambda y: 0.2 * np.cos(2 * y) - 0.2, 0.6,
             "mild (a = 1 + 0.4 cos x)"),
    "poisson": (lambda y: 1 + 0.3 * (POI(y) - 1), lambda y: 0.3 * np.sin(y), Z0, 0.8,
                "Poisson kernel type"),
    "pert": (lambda y: 1 + 0.1 * np.cos(y), Z0, Z0, 0.9, "small amplitude (a = 1 + 0.1 cos x)"),
    "lip": (lambda y: 1 + 0.5 * np.abs(np.sin(y)), lambda y: 0.3 * np.sin(y), Z0, 1.0,
            "Lipschitz with kink"),
    "hold03": (lambda y: 1 + 0.8 * np.abs(np.sin(y)) ** 0.3, lambda y: 0.3 * np.sin(y), Z0, 1.0, "Hoelder-0.3"),
    "cont": (lambda y: 1 + 0.5 * wlog(y), lambda y: 0.3 * np.sin(y), Z0, 1.0,
             "continuous, modulus 1/log(1/r)"),
}


def grid(G):
    return 2 * np.pi * np.arange(G) / G


def Lspec(A, B, C, G):
    """Fourier collocation matrix of L = a d^2 + b d + c on G points."""
    x = grid(G)
    k = np.fft.fftfreq(G, 1.0 / G)
    E = np.fft.fft(np.eye(G), axis=0)
    D = np.real(np.fft.ifft(E * (1j * k * (np.abs(k) < G / 2))[:, None], axis=0))
    D2 = np.real(np.fft.ifft(E * (-k ** 2)[:, None], axis=0))
    return A(x)[:, None] * D2 + B(x)[:, None] * D + np.diag(C(x))


def FG(A, B, C, G, h):
    """Frozen Gaussian step on the grid: positive kernel, rows renormalised to mass one."""
    x = grid(G)
    Lp = 2 * np.pi
    a, b, c = A(x), B(x), C(x)
    d = x[None, :] - (x + b * h)[:, None]
    d = (d + Lp / 2) % Lp - Lp / 2
    var = 2 * a * h
    K = np.zeros((G, G))
    for p in (-1, 0, 1):
        K += np.exp(-(d + Lp * p) ** 2 / (2 * var[:, None]))
    K /= K.sum(1, keepdims=True)
    return K * np.exp(h * c)[:, None]


def ninf(M):
    return float(np.abs(M).sum(1).max())


C_SQRT = (1 + 4 * np.exp(-1.5)) / (2 * np.sqrt(np.pi))


def predicted_sqrt_const(A):
    """Constant of the half-order theorem: C_SQRT * sup |a'| / sqrt(a)."""
    x = np.linspace(0, 2 * np.pi, 400001)
    a = A(x)
    ap = np.gradient(a, x)
    return float(C_SQRT * (np.abs(ap) / np.sqrt(a)).max())


def h1_ladder(name, G, hmax=0.4, res=6.0):
    """Local error ||R(h) - e^{hL}|| on the ladder h0, 2h0, 4h0, ... (one expm, then squaring)."""
    A, B, C, amin, _ = CL[name]
    dx = 2 * np.pi / G
    h0 = (res * dx) ** 2 / (2 * amin)
    E = sl.expm(h0 * Lspec(A, B, C, G))
    h, rows = h0, []
    while h < hmax:
        rows.append([h, ninf(FG(A, B, C, G, h) - E)])
        E = E @ E
        h *= 2
    return rows


def h1b(name, G, taus, js=(1, 2, 4, 8)):
    """j-step errors ||R(tau/j)^j - e^{tau L}||."""
    A, B, C, _, _ = CL[name]
    L = Lspec(A, B, C, G)
    out = []
    for tau in taus:
        E = sl.expm(tau * L)
        out.append([tau] + [ninf(np.linalg.matrix_power(FG(A, B, C, G, tau / j), j) - E) for j in js])
    return out


def h2_errors(name, G, tau, M):
    """e_m(tau) = ||S_m(tau) - e^{tau L}|| for m = 1..M."""
    A, B, C, _, _ = CL[name]
    E = sl.expm(tau * Lspec(A, B, C, G))
    D = [np.linalg.matrix_power(FG(A, B, C, G, tau / j), j) - E for j in range(1, M + 1)]
    errs = []
    for m in range(1, M + 1):
        w = cw(m)
        errs.append(ninf(sum(float(w[j]) * D[j] for j in range(m))))
    return errs


# ------------------------------------------------------------------ linearised multiplier
def Gfun(y):
    y = np.asarray(y, float)
    with np.errstate(over='ignore', invalid='ignore', divide='ignore'):
        return np.where(np.abs(y) < 1e-8, 1 - y / 2, np.where(y > 700, 0.0, y / np.expm1(np.minimum(y, 700))))


_BNF = None


def bernoulli_over_factorial(nmax=300):
    global _BNF
    if _BNF is None:
        _BNF = np.array([float(mp.bernoulli(n) / mp.factorial(n)) for n in range(nmax + 1)])
    return _BNF


def tail_small(y, m):
    """G(y) - T_{m-1}(y) = sum_{n>=m} B_n/n! y^n for |y| < pi (no cancellation)."""
    b = bernoulli_over_factorial()
    acc = np.zeros_like(y)
    p = y ** m
    for n in range(m, m + 140):
        acc += b[n] * p
        p = p * y
    return acc


def rho_all(w, M):
    """rho_m(w) = sum_j c_j G(w/j) - 1, m = 1..M, real w.
    m <= 3: direct; 4 <= m <= 10: Bernoulli tails for |w| < pi, direct otherwise;
    m >= 11: closed form rho_m(w) = sum_{q != 0} prod_{j<=m} (1 - 2 pi i q j / w)^{-1}."""
    w = np.asarray(w, float)
    R = np.zeros((M, w.size))
    small = np.abs(w) < np.pi
    for m in range(1, min(M, 10) + 1):
        c = [float(x) for x in cw(m)]
        R[m - 1] = sum(c[j - 1] * Gfun(w / j) for j in range(1, m + 1)) - 1
        if m >= 4 and small.any():
            R[m - 1, small] = sum(c[j - 1] * tail_small(w[small] / j, m) for j in range(1, m + 1))
    if M < 11:
        return R
    nz = np.abs(w) > 1e-12
    ww = w[nz]
    Q = int(np.abs(ww).max() * 4 / (2 * np.pi)) + 60 if ww.size else 0
    acc = np.zeros((M, ww.size))
    for q0 in range(1, Q + 1, 64):
        q = np.arange(q0, min(Q, q0 + 63) + 1)[:, None]
        p = np.ones((q.shape[0], ww.size), complex)
        for j in range(1, M + 1):
            p = p / (1 - 2j * np.pi * q * j / ww[None, :])
            if j >= 11:
                acc[j - 1] += 2 * p.real.sum(0)
    R[10:, nz] = acc[10:]
    return R


def lin_norms(nu, M, a0=1.0, dz=0.05):
    """L1 norms of the kernels of Mtil_m(zeta) = -zeta^2 g(zeta) rho_m(w), w = -a0 nu (2 zeta + nu),
    g = (e^{-a0 (zeta+nu)^2} - e^{-a0 zeta^2}) / w (rescaled variables zeta = sqrt(tau) xi, nu = sqrt(tau) eta)."""
    lo = min(0.0, -nu) - 12 / np.sqrt(a0)
    hi = max(0.0, -nu) + 12 / np.sqrt(a0)
    N = int(2 ** np.ceil(np.log2((hi - lo) / dz)))
    z = lo + dz * np.arange(N)
    w = -a0 * nu * (2 * z + nu)
    with np.errstate(divide='ignore', invalid='ignore'):
        g = np.where(np.abs(w) < 1e-10, np.exp(-a0 * z ** 2) * (1 + w / 2),
                     (np.exp(-a0 * (z + nu) ** 2) - np.exp(-a0 * z ** 2)) / np.where(w == 0, 1, w))
    R = rho_all(w, M)
    dx = 2 * np.pi / (N * dz)
    return np.array([float(np.abs(np.fft.fft(-z ** 2 * g * R[m]) * dz / (2 * np.pi)).sum() * dx) for m in range(M)])


def lin_table(taus, M, kmax=46, amp=0.3):
    out = {}
    for tau in taus:
        s = np.sqrt(tau)
        cosK = lin_norms(s, M)
        poi = np.zeros(M)
        for k in range(1, kmax + 1):
            poi += amp * R_POI ** k * (lin_norms(s * k, M) + lin_norms(-s * k, M))
        out[tau] = {"cos": cosK, "poisson": poi}
    return out


def fd_check(G=256, tau=0.2, eps=1e-4, mmax=6, a0=1.0):
    """Exact multiplier formula for the first variation in eps (a = a0 + eps cos x) vs central differences."""
    kk = np.fft.fftfreq(G, 1.0 / G)

    def err(e, m):
        A = lambda y: a0 + e * np.cos(y)
        E = sl.expm(tau * Lspec(A, Z0, Z0, G))
        c = cw(m)
        return sum(float(c[j - 1]) * np.linalg.matrix_power(FG(A, Z0, Z0, G, tau / j), j)
                   for j in range(1, m + 1)) - E

    F = np.fft.fft(np.eye(G), axis=0)
    Fi = np.fft.ifft(np.eye(G), axis=0)
    rows = []
    for m in range(1, mmax + 1):
        FD = (err(eps, m) - err(-eps, m)) / (2 * eps)
        T = np.zeros((G, G), complex)
        for eta in (1, -1):
            zeta = np.sqrt(tau) * kk
            nu = np.sqrt(tau) * eta
            w = -a0 * nu * (2 * zeta + nu)
            with np.errstate(divide='ignore', invalid='ignore'):
                g = np.where(np.abs(w) < 1e-10, np.exp(-a0 * zeta ** 2) * (1 + w / 2),
                             (np.exp(-a0 * (zeta + nu) ** 2) - np.exp(-a0 * zeta ** 2)) / np.where(w == 0, 1, w))
            Mv = -zeta ** 2 * g * rho_all(w, m)[m - 1]
            for i, k in enumerate(kk):
                if abs(k + eta) < G / 2:
                    T[int((k + eta) % G), i] += 0.5 * Mv[i]
        Op = np.real(Fi @ T @ F)
        rows.append({"m": m, "norm_fd": ninf(FD), "norm_formula": ninf(Op), "rel_diff": ninf(FD - Op) / ninf(FD),
                     "kernel_L1_bound": float(lin_norms(np.sqrt(tau), m, a0)[m - 1])})
    return rows


def sabs(m):
    return float(sum(abs(c) for c in cw(int(m))))


def fp_floor(m):
    return 3e-13 * sabs(m)


# ==================================================================== 1. weights
ok = True
for m in range(1, 31):
    c = cw(m)
    mom = [sum(cj * Fraction(1, j ** k) for j, cj in enumerate(c, 1)) for k in range(1, m + 1)]
    sabsm = sum(abs(cj) * Fraction(1, j ** m) for j, cj in enumerate(c, 1))
    ok &= (sum(c) == 1 and all(x == 0 for x in mom[:-1]) and mom[-1] == Fraction((-1) ** (m + 1), factorial(m))
           and sabsm == Fraction(2 ** m - 1, factorial(m)))
check("weights exact (m <= 30): sum c_j = 1, sum c_j j^-k = 0 (k < m), sum c_j j^-m = (-1)^(m+1)/m!", ok)

# ==================================================================== 2. remainder rho_m
mp.mp.dps = 120


def rho_mp(w, m):
    c = cw(m)
    s = mp.mpf(0)
    for j in range(1, m + 1):
        y = mp.mpf(w) / j
        s += mp.mpf(c[j - 1].numerator) / c[j - 1].denominator * (y / mp.expm1(y))
    return s - 1


worst = 0.0
for m in (4, 6, 9, 11, 13, 20, 28):
    for w in (0.3, 2.0, -5.0, 17.0, -60.0, 150.0):
        a = float(rho_all(np.array([w]), m)[m - 1][0])
        b = float(rho_mp(w, m))
        worst = max(worst, abs(a - b) / abs(b))
wgrid = np.r_[-np.logspace(-2, 2.5, 60), np.logspace(-2, 2.5, 60)]
Rg = rho_all(wgrid, 30)
ratio_b = 0.0
for m in range(2, 31):
    bound = 2 * float(mp.zeta(m)) * (np.abs(wgrid) / (2 * np.pi)) ** m / factorial(m)
    ratio_b = max(ratio_b, float(np.max(np.abs(Rg[m - 1]) / bound)))
check("Richardson remainder: closed form vs 120-digit evaluation, |rho_m(w)| <= 2 zeta(m)(|w|/2pi)^m/m!",
      worst < 1e-5 and ratio_b <= 1 + 1e-9, f"max rel err {worst:.1e}, max ratio {ratio_b:.3f}")

# ==================================================================== 3. table of N2 (local error)
GRIDS = (1024, 2048) if FULL else (2048,)
H1 = {}
for G in GRIDS:
    for nm in ("const", "strong", "poisson", "lip", "hold03", "cont"):
        if nm == "const" and G == 2048 and not FULL:
            continue          # constant coefficients: G = 1024 suffices in default mode
        H1[(nm, G)] = h1_ladder(nm, G)
if not FULL:
    H1[("const", 1024)] = h1_ladder("const", 1024)
print(f"  local-error ladders done ({time.time() - T0:.0f} s)", flush=True)
PRED = {nm: predicted_sqrt_const(CL[nm][0]) for nm in ("strong", "poisson", "lip")}

cst = max(r[1] for (nm, G), lad in H1.items() if nm == "const" for r in lad)
check("constant coefficients: discretised ||R(h) - e^{hL}|| tiny", cst < 1e-9, f"{cst:.1e}  (paper: <= 1.3e-10)")


def slope(lad, k=4):
    h = np.log([r[0] for r in lad[:k]])
    e = np.log([r[1] for r in lad[:k]])
    return float(np.polyfit(h, e, 1)[0])


PAPER_N2 = {"strong": (0.502, 0.9560, 0.9550), "poisson": (0.499, 0.3688, 0.3693),
            "lip": (0.494, 0.276, 0.267), "hold03": (0.108, None, None), "cont": (0.071, None, None)}
print("\n  Table N2 (G = 2048):  class | slope (paper) | h^-1/2 * err (paper) | theorem constant (paper)")
SL = {}
for nm in ("strong", "poisson", "lip", "hold03", "cont"):
    lad = H1[(nm, 2048)]
    SL[nm] = slope(lad)
    p = PAPER_N2[nm]
    s = f"  {CL[nm][4]:32s} | {SL[nm]:.3f} ({p[0]:.3f})"
    if p[1] is not None:
        s += f" | {lad[0][1] / np.sqrt(lad[0][0]):.4f} ({p[1]}) | {PRED[nm]:.4f} ({p[2]})"
    print(s)
print()
ok = True
for nm in ("strong", "poisson"):
    lad = H1[(nm, 2048)]
    dev = [abs(r[1] / np.sqrt(r[0]) / PRED[nm] - 1) for r in lad]
    ok &= dev[0] < 0.015 and dev[0] <= dev[-1]
check("half-order theorem constant matched within 1.5% at the smallest h (strong, Poisson)", ok)
hq = [r[1] / r[0] ** 0.15 for r in H1[("hold03", 2048)]]
cl = [r[1] for r in H1[("cont", 2048)]]
check("slopes: 1/2 for analytic and Lipschitz; err/h^0.15 bounded for Hoelder-0.3; monotone, no rate, "
      "for the continuous class",
      all(0.45 <= SL[nm] <= 0.55 for nm in ("strong", "poisson", "lip")) and max(hq) / min(hq) < 1.25
      and 0.05 <= SL["hold03"] <= 0.2 and all(cl[i] < cl[i + 1] for i in range(len(cl) - 1)) and SL["cont"] < 0.1)
for nm in (("strong", "poisson", "lip", "hold03", "cont") if FULL else ()):
    a = {round(r[0], 12): r[1] for r in H1[(nm, 1024)]}
    b = {round(r[0], 12): r[1] for r in H1[(nm, 2048)]}
    d = max(abs(a[h] / b[h] - 1) for h in sorted(set(a) & set(b)))
    check(f"grid agreement G = 1024 vs 2048 ({nm})", d < (0.02 if nm in ("strong", "poisson", "lip") else 0.06),
          f"max rel diff {d:.3f}")

# ==================================================================== 4. j-step law
vals_all = []
for nm in ("strong", "poisson"):
    row = h1b(nm, 1024, [0.0125])[0]
    tau = row[0]
    vals = [j * row[i + 1] / np.sqrt(tau) / PRED[nm] for i, j in enumerate((1, 2, 4, 8))]
    vals_all += vals
    print(f"  j-step law, {nm}, tau = {tau}: j*err/(sqrt(tau)*pred) for j = 1,2,4,8: "
          + ", ".join(f"{v:.3f}" for v in vals))
check("j-step law: observed ratios in [0.98, 1.03] (paper: [0.98, 1.03])",
      0.975 <= min(vals_all) and max(vals_all) <= 1.035, f"range [{min(vals_all):.3f}, {max(vals_all):.3f}]")

# ==================================================================== 5. theta per order
TH_G = 1024
thetas = []
th_txt = []
for nm in ("strong", "mild", "poisson", "pert"):
    e1 = h2_errors(nm, TH_G, 0.05, 6)
    e2 = h2_errors(nm, TH_G, 0.1, 6)
    th = [float(np.log(e2[m - 1] / e1[m - 1]) / np.log(2) / m) for m in range(1, 7)
          if min(e1[m - 1], e2[m - 1]) > 100 * fp_floor(m)]
    thetas += th
    th_txt.append(f"{nm}: " + ", ".join(f"{t:.2f}" for t in th))
print(f"  theta_m/m (tau 0.05 -> 0.1, G = {TH_G}, m <= 6): " + "; ".join(th_txt))
check("theta_m/m in [0.40, 0.54] across smooth classes (paper: [0.40, 0.54])",
      0.395 <= min(thetas) and max(thetas) <= 0.545, f"range [{min(thetas):.2f}, {max(thetas):.2f}]")
print(f"  ({time.time() - T0:.0f} s)", flush=True)

# ==================================================================== 6. beta fits (full nonlinear scheme)
def fit_beta(errs):
    m = np.arange(1, len(errs) + 1)
    e = np.array(errs)
    last = next((k for k in range(2, len(e) + 1) if e[k - 1] <= fp_floor(k)), len(e) + 1) - 1
    s = (m >= 2) & (m <= last)
    if s.sum() < 4:
        return None
    X = np.c_[np.ones(s.sum()), m[s], [lgamma(k + 1) for k in m[s]]]
    c = np.linalg.lstsq(X, np.log(e[s]), rcond=None)[0]
    return {"window": (2, int(last)), "npts": int(s.sum()), "Gamma": float(np.exp(c[1])), "beta_minus_1": float(c[2])}


H2 = {}
TAUS = (0.8, 0.4, 0.2, 0.1, 0.05) if FULL else (0.8, 0.2, 0.05)
for nm in ("strong", "mild", "poisson", "pert"):
    for tau in TAUS:
        H2[(nm, 512, tau)] = h2_errors(nm, 512, tau, 16)
fits = {k: fit_beta(v) for k, v in H2.items()}
long_w = [f["beta_minus_1"] for f in fits.values() if f and f["npts"] >= 10]
short_pert = [fits[("pert", 512, t)]["beta_minus_1"] for t in TAUS]
print("  beta - 1 fits (G = 512, model A Gamma^m (m!)^(beta-1)):")
for k, f in fits.items():
    if f:
        print(f"    {k[0]:8s} tau = {k[2]:<5} window m = {f['window'][0]}..{f['window'][1]:<3} "
              f"beta-1 = {f['beta_minus_1']:.2f}")
check("beta - 1 on long windows (>= 10 points) within [0.15, 0.56] (paper: [0.15, 0.56])",
      len(long_w) >= 6 and 0.14 <= min(long_w) and max(long_w) <= 0.57,
      f"range [{min(long_w):.2f}, {max(long_w):.2f}]")
check("beta - 1 on short windows at small amplitude in about 0.7 - 1.1 (paper: 0.7 - 1.1)",
      0.65 <= min(short_pert) and max(short_pert) <= 1.15,
      f"pert, tau = {TAUS}: " + ", ".join(f"{v:.2f}" for v in short_pert))
if FULL:
    for nm in ("strong", "mild", "poisson", "pert"):
        for t in (0.2, 0.1):
            a = H2[(nm, 512, t)][:12]
            b = h2_errors(nm, 1024, t, 12)
            d = max(abs(a[m - 1] / b[m - 1] - 1) for m in range(1, 13) if min(a[m - 1], b[m - 1]) > 1e3 * fp_floor(m))
            check(f"grid agreement of e_m(tau), G = 512 vs 1024 ({nm}, tau = {t})", d < 0.1, f"{d:.3f}")
print(f"  ({time.time() - T0:.0f} s)", flush=True)

# ==================================================================== 7. linearised error
lin = lin_table((0.8, 0.4, 0.2, 0.1), 30) if FULL else lin_table((0.4, 0.2), 20, kmax=30)
okc = okp = okmono = True
for tau, dd in lin.items():
    for cls in ("cos", "poisson"):
        y = np.log(dd[cls])
        m = np.arange(1, len(y) + 1)
        s = m >= 4
        X = np.c_[np.ones(s.sum()), m[s], [lgamma(k + 1) for k in m[s]]]
        bm1 = float(np.linalg.lstsq(X, y[s], rcond=None)[0][2])
        print(f"  linearised error, phi = {cls:7s} tau = {tau}: beta - 1 = {bm1:.2f}")
        if cls == "cos":
            okc &= -0.8 <= bm1 <= -0.35
        else:
            okp &= 0.0 <= bm1 <= 0.5
    okmono &= bool(np.all(np.diff(dd["cos"]) < 0))
check("linearised error: beta = 1/2 for phi = cos x, beta - 1 in [0, 0.5] for the Poisson kernel",
      okc and okp and okmono)
fd = fd_check()
check("exact multiplier formula = finite differences (m <= 4), and below the kernel L1 bound",
      all(r["rel_diff"] < 1e-4 for r in fd if r["m"] <= 4)
      and all(r["norm_formula"] <= r["kernel_L1_bound"] * (1 + 1e-6) for r in fd),
      ", ".join(f"m={r['m']}: {r['rel_diff']:.1e}" for r in fd))
lin_fd = {r["m"]: r["norm_fd"] for r in fd}
pert = H2[("pert", 512, 0.2)]
r1, r2 = pert[0] / (0.1 * lin_fd[1]), pert[1] / (0.1 * lin_fd[2])
check("linearisation reproduces the full scheme at m = 1, 2 (a = 1 + 0.1 cos x)",
      abs(r1 - 1) < 0.05 and abs(r2 - 1) < 0.1, f"ratios {r1:.3f}, {r2:.3f}")

ALL = all(CHECKS)
print(f"\nruntime {time.time() - T0:.1f} s")
print(f"all checks passed: {ALL}")
sys.exit(0 if ALL else 1)
