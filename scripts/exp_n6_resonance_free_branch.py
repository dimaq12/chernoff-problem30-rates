#!/usr/bin/env python3
r"""Experiment N6 (the resonance-free branch bound) of the paper
"Chernoff approximations on UC_b: an impossibility theorem for finite-reading schemes and an
exponential rate for a model class of coefficients"
(Section "Numerical experiments", subsection "Experiment N6: the resonance-free branch bound",
table of checks E1--E7).

Setting: a = a0 + eps cos x, b = c = 0, frozen-Gaussian step, in-step Richardson weights
c_j^{(m)} = (-1)^{m-j} j^m / (j! (m-j)!).  The discrete Dyson-branch multipliers F(1/j) are
evaluated exactly in high precision (mpmath, up to 110 digits) via complete homogeneous symmetric
polynomials, and J(0) (the divided difference of exp) via its power series, so that no
floating-point cancellation occurs.  The checks are:

  E1  |prod_j (1 - j u)| >= m! |Im u|^m on random u; |G(x)| <= C_eta (1 + |x|) away from
      2 pi i Z \ {0}, G(x) = x/(e^x - 1); the numerical value G_pi = max_{|x|<=pi}|G| versus the
      provable bound e^{pi/2} pi/2.
  E2  the Hermite--Genocchi / imaginary-axis contour bound for the Richardson error of one
      branch (the main branch lemma of the section on the exponential rate), 36 random node
      configurations including repeated nodes.
  E3  the contour identity on the unbounded contour Gamma_infty (arc |u| = r0 plus two rays at
      angle pi/6 from iR) against the direct sum sum_j c_j F(1/j) - F(0).
  E4  the node-derivative lemma (finite differences with step 1e-25), 18 configurations.
  E5  the frequency-budget lemma, 300 samples.
  E6  the per-branch bound in the proof of the exponential L^2 theorem at m = floor(kappa_A/tau),
      14 random branches.
  E7  decay in m of sum_b prod c sup|E_b| at tau = 0.5/m, N = 1, 2 (slopes of ln per unit m).

Output: one PASS/FAIL line per check with the computed ratios next to the values reported in the
paper, and a final line "all checks passed: True/False".  Exit status 0 iff every check passes.

Usage:  python3 exp_n6_resonance_free_branch.py      (about 10 s on a laptop; no --full mode is
        needed, the default run is the complete experiment reported in the paper)
Requires: mpmath.
"""
import math
import random
import sys
import time

import mpmath as mp

T0 = time.time()
CHECKS = {}
random.seed(136)

PI = math.pi
BETA = PI / 6                      # rays at angle beta from the imaginary axis
CC = PI * math.sin(BETA)           # c = pi sin beta = pi/2 (perturbation radius |u| rho <= c)
ETA = CC                           # distance to 2 pi i Z \ {0} kept on the rays
GPI_NUM = PI / (1 - math.exp(-PI)) # max_{|x|<=pi} |G| (numerical, attained at x = -pi)
GPI_PROV = math.exp(PI / 2) * PI / 2   # provable: e^{R/2}(R/2)/sin(R/2), R = pi


def check(name, ok, paper=None, **info):
    CHECKS[name] = bool(ok)
    msg = f"[{'PASS' if ok else 'FAIL'}] {name}: " + ", ".join(f"{k}={v}" for k, v in info.items())
    if paper:
        msg += f"   (paper: {paper})"
    print(msg, flush=True)


# ---------------------------------------------------------------- exact branch quantities (mpmath)
def hvec(xs, nmax):
    """complete homogeneous symmetric polynomials h_0..h_nmax of xs."""
    H = [mp.mpf(1)] + [mp.mpf(0)] * nmax
    for x in xs:
        for n in range(1, nmax + 1):
            H[n] = H[n] + x * H[n - 1]
    return H


def F_disc(mu, N, k, j):
    """F(1/j) = u^{N-k} J(1/j),  J(1/j) = u^k sum_l prod_r e^{u mu_r l_r}  (discrete simplex sum)."""
    if j < k:
        return mp.mpf(0)
    u = mp.mpf(1) / j
    H = hvec([mp.e ** (u * x) for x in mu], j - k)
    return u ** (N - k) * mp.e ** (u * sum(mu[:k])) * u ** k * H[j - k]


def dd_exp(mu):
    """divided difference of exp at mu (= simplex integral J(0)), confluent nodes allowed."""
    k = len(mu) - 1
    c = (max(mu) + min(mu)) / 2
    s = float((max(mu) - min(mu)) / 2)
    nmax = int(6 * s + 2 * k + 120)
    H = hvec([x - c for x in mu], nmax)
    tot = mp.mpf(0)
    for n in range(k, nmax + k + 1):
        tot += H[n - k] / mp.factorial(n)
    return mp.e ** c * tot


_CW = {}


def cw(m):
    if m not in _CW:
        _CW[m] = [mp.mpf((-1) ** (m - j) * j ** m) / (mp.factorial(j) * mp.factorial(m - j)) for j in range(1, m + 1)]
    return _CW[m]


def err(mu, N, k, m):
    c = cw(m)
    S = mp.fsum(c[j - 1] * F_disc(mu, N, k, j) for j in range(1, m + 1))
    return S - (dd_exp(mu) if k == N else 0)


# ---------------------------------------------------------------- the bounds being tested
def lemR_bound(mu, N, k, m, G=GPI_PROV):
    """Branch lemma: |err| <= e^{max mu}/m! sec^m(beta) e^k [G^{k+1} + (2/pi)((pi+1)C)^{k+1}]
       (2s/(pi-c))^{m-N} max(2s/((pi-c)k), 1/c)^k,  C = max(G, G/eta, 1.582)."""
    s = (max(mu) - min(mu)) / 2
    C = max(G, G / ETA, 1.582)
    K = G ** (k + 1) + (2 / PI) * ((PI + 1) * C) ** (k + 1)
    return (math.exp(max(mu)) / math.factorial(m) / math.cos(BETA) ** m * math.e ** k * K
            * (2 * s / (PI - CC)) ** (m - N) * max(2 * s / ((PI - CC) * k), 1 / CC) ** k)


def lemRp_bound(mu, N, k, m, G=GPI_PROV):
    """Node-derivative lemma: |d err/d mu_r| <= 2 e^{k+1} e^{max mu}/m! sec^m(beta) [G^{k+1} + (2/pi)((pi+1)C)^{k+1}]
       (2s/(pi-c))^{m-N-1} max(2s/((pi-c)k), 2/c)^{k+1}."""
    s = (max(mu) - min(mu)) / 2
    C = max(G, G / ETA, 1.582)
    K = G ** (k + 1) + (2 / PI) * ((PI + 1) * C) ** (k + 1)
    return (2 * math.e ** (k + 1) * math.exp(max(mu)) / math.factorial(m) / math.cos(BETA) ** m * K
            * (2 * s / (PI - CC)) ** (m - N - 1) * max(2 * s / ((PI - CC) * k), 2 / CC) ** (k + 1))


def random_branch(N):
    """composition p of N, shifts eta_r with |eta_r| <= p_r, eta_r = p_r mod 2; returns p, eta, Pi c."""
    cuts = sorted(random.sample(range(1, N), random.randint(0, N - 1))) if N > 1 else []
    pts = [0] + cuts + [N]
    p = [pts[i + 1] - pts[i] for i in range(len(pts) - 1)]
    eta, pc = [], 1.0
    for pr in p:
        i = random.randint(0, pr)
        e = pr - 2 * i
        eta.append(e)
        pc *= math.comb(pr, i) / 2 ** pr
    return p, eta, pc


def branch_E(p, eta, z0, tau, a0, m):
    """exact branch Richardson error E_b(zeta_0) = P * err (real zeta_0)."""
    N, k = sum(p), len(p)
    z = [mp.mpf(z0)]
    for e in eta:
        z.append(z[-1] + mp.sqrt(tau) * e)
    mu = [-a0 * x * x for x in z]
    P = mp.mpf(1)
    for r in range(k):
        P *= z[r] ** (2 * p[r]) / mp.factorial(p[r])
    return P * err(mu, N, k, m), mu


# ======================================================================== E1
def E1():
    mp.mp.dps = 30
    worstK = 0.0
    for _ in range(4000):
        m = random.randint(1, 40)
        u = complex(random.uniform(-3, 3), random.uniform(-3, 3))
        prod = 1.0
        for j in range(1, m + 1):
            prod *= abs(1 - j * u)
        rhs = math.factorial(m) * abs(u.imag) ** m
        worstK = max(worstK, rhs / prod)
    # G bound on x with dist(x, 2 pi i Z \ {0}) >= eta
    C = max(GPI_NUM, GPI_NUM / ETA, 1.582)
    worstG = 0.0
    n = 0
    while n < 20000:
        x = complex(random.uniform(-40, 40), random.uniform(-60, 60))
        q = round(x.imag / (2 * PI))
        dists = [abs(x - 2j * PI * qq) for qq in (q - 1, q, q + 1) if qq != 0]
        if min(dists) < ETA:
            continue
        n += 1
        g = abs(x / (complex(mp.expm1(x)))) if x != 0 else 1.0
        worstG = max(worstG, g / (C * (1 + abs(x))))
    # G_pi numerically: max over |x| = pi (maximum principle)
    gp = max(abs(complex(mp.mpc(PI * math.cos(t), PI * math.sin(t)) / mp.expm1(mp.mpc(PI * math.cos(t), PI * math.sin(t)))))
             for t in [2 * PI * i / 2000 for i in range(2000)])
    check("E1_kernel_and_G_bounds", worstK <= 1 + 1e-12 and worstG <= 1 and gp <= GPI_PROV and abs(gp - GPI_NUM) < 1e-6,
          max_kernel_ratio=round(worstK, 6), max_G_ratio=round(worstG, 4), G_pi_numeric=round(gp, 5),
          G_pi_provable=round(GPI_PROV, 4),
          paper="ratios <= 0.9996, <= 0.37; G_pi = 3.2835 <= 7.556")


# ======================================================================== E2
def E2():
    mp.mp.dps = 110
    rows, worst, worst_num = [], 0.0, 0.0
    for t in range(36):
        m = random.randint(6, 28)
        N = random.randint(1, (m - 2) // 2)
        k = random.randint(1, N)
        if t % 3 == 0:
            mu = [-random.uniform(0, random.choice([0.3, 3, 12, 30])) for _ in range(k + 1)]
        else:  # path-generated nodes (repeated values allowed)
            tau = random.choice([0.005, 0.05, 0.3])
            z = [random.uniform(0, 6)]
            for r in range(k):
                z.append(z[-1] + math.sqrt(tau) * random.choice([-2, -1, 1, 2]))
            mu = [-x * x for x in z]
        mum = [mp.mpf(x) for x in mu]
        e = abs(err(mum, N, k, m))
        b = lemR_bound(mu, N, k, m)
        bn = lemR_bound(mu, N, k, m, G=GPI_NUM)
        worst = max(worst, float(e) / b)
        worst_num = max(worst_num, float(e) / bn)
        rows.append(dict(m=m, N=N, k=k, s=round((max(mu) - min(mu)) / 2, 3), err=float(e), bound=b))
    check("E2_branch_lemma_bound", worst <= 1 and worst_num <= 1, configs=len(rows), max_ratio_provable=f"{worst:.2e}",
          max_ratio_numericG=f"{worst_num:.2e}", paper="36 configurations, max error/bound = 6.2e-8")


# ======================================================================== E3
def E3():
    def G(x):
        return mp.mpf(1) if x == 0 else x / mp.expm1(x)

    def Fu(mu, N, k, u):
        tot = 0
        for r in range(k + 1):
            w = mu[r]
            pr = mp.e ** w
            for s_ in range(k):
                pr *= G(u * (w - mu[s_]))
            pr *= G(-u * (w - mu[k]))
            den = 1
            for s_ in range(k + 1):
                if s_ != r:
                    den *= (mu[r] - mu[s_])
            tot += pr / den
        return u ** (N - k) * tot

    def Kinv(u, m):
        pr = 1
        for j in range(1, m + 1):
            pr *= (1 - j * u)
        return 1 / pr

    worst = 0.0
    out = []
    for (m, N, k, mu) in [(12, 3, 3, [-5.1, -3.3, -2.0, -0.4]), (15, 2, 1, [-4.0, -0.7]), (11, 4, 3, [-6.0, -4.5, -1.2, -1.1])]:
        mum = [mp.mpf(x) for x in mu]
        mp.mp.dps = 90
        e = err(mum, N, k, m)
        mp.mp.dps = 25
        s = (max(mu) - min(mu)) / 2
        r0 = (PI - CC) / (2 * s)
        th0 = PI / 2 - BETA
        f = lambda u: Fu(mum, N, k, u) * Kinv(u, m) / u
        arc = mp.quad(lambda t: f(r0 * mp.e ** (1j * t)) * 1j * r0 * mp.e ** (1j * t), [th0, PI, 2 * PI - th0])
        e1, e2 = mp.e ** (1j * th0), mp.e ** (-1j * th0)
        up = mp.quad(lambda r: f(r * e1) * e1, [r0, 10 * r0, mp.inf])
        lo = mp.quad(lambda r: f(r * e2) * e2, [r0, 10 * r0, mp.inf])
        ec = -(arc + lo - up) / (2j * mp.pi)
        rel = float(abs(ec - e) / abs(e))
        worst = max(worst, rel)
        out.append(dict(m=m, N=N, k=k, direct=float(e), contour=float(ec.real), rel=rel))
    check("E3_contour_identity_off_iR", worst < 1e-6, max_rel_diff=f"{worst:.1e}",
          paper="relative difference <= 2.1e-7")


# ======================================================================== E4
def E4():
    mp.mp.dps = 110
    worst = 0.0
    n = 0
    for t in range(18):
        m = random.randint(8, 26)
        N = random.randint(1, (m - 3) // 2)
        k = random.randint(1, N)
        mu = sorted([-random.uniform(0, random.choice([1, 5, 15])) for _ in range(k + 1)])
        r = random.randint(0, k)
        h = mp.mpf(10) ** -25
        mup = [mp.mpf(x) for x in mu]
        mum = list(mup)
        mup[r] += h
        mum[r] -= h
        d = abs((err(mup, N, k, m) - err(mum, N, k, m)) / (2 * h))
        b = lemRp_bound(mu, N, k, m)
        worst = max(worst, float(d) / b)
        n += 1
    check("E4_node_derivative_bound", worst <= 1, configs=n, max_ratio=f"{worst:.2e}",
          paper="18 configurations, max ratio 2.5e-10")


# ======================================================================== E5
def budget_closed(m, N, k, a0, kappa):
    thB = (4 / PI) * math.sqrt(2 * a0 * kappa / math.e)
    gB = 2 / (math.e * a0)
    return 2 * math.e ** m * thB ** (m - N) * (gB * math.exp(1 / math.e + a0 * kappa / 2)) ** N


def E5():
    worst = 0.0
    n = 0
    for t in range(300):
        a0 = random.choice([0.3, 1.0, 2.5])
        kappa = min(1, 1 / a0) / 50
        m = random.randint(4, 60)
        N = random.randint(1, (m - 2) // 2)
        k = random.randint(1, N)
        tau = kappa / m
        D = N * math.sqrt(tau)
        best = -1e300
        for i in range(1, 3001):
            tt = 30 * math.sqrt(m / a0) * i / 3000
            X = tt + D
            s = a0 * D * X
            lg = (2 * N * math.log(X) + (m - N) * math.log(4 * s / PI) + k * math.log(max(1, 2 * s / k))
                  - a0 * tt * tt - math.lgamma(m + 1))
            best = max(best, lg)
        ratio = math.exp(best - math.log(budget_closed(m, N, k, a0, kappa)))
        worst = max(worst, ratio)
        n += 1
    check("E5_budget_lemma", worst <= 1, samples=n, max_ratio=f"{worst:.2e}",
          paper="300 samples, max ratio 7.1e-5")


# ======================================================================== E6, E7
def per_branch_bound(pc, N, k, m, a0, kappa, G=GPI_PROV):
    K2 = math.e * (2 / PI) * (PI + 2) * G      # e (2/pi) (pi+2) G_pi  (branch lemma, beta = pi/6)
    K2 = max(K2, (PI + 2) * G)
    Lam = 1 / math.cos(BETA)
    # the per-branch bound of Step 2 of the exponential L^2 theorem carries the prefactor pi/(2e)
    return pc * (PI / (2 * math.e)) * K2 ** (k + 1) * Lam ** m * budget_closed(m, N, k, a0, kappa)


def E6():
    mp.mp.dps = 110
    worst = 0.0
    rows = []
    for t in range(14):
        a0 = random.choice([0.5, 1.0, 2.0])
        kappa = min(1, 1 / a0) / 50
        m = random.randint(4, 22)
        tau = kappa / m
        N = random.randint(1, (m - 2) // 2)
        p, eta, pc = random_branch(N)
        k = len(p)
        sup = mp.mpf(0)
        for i in range(36):
            z0 = 6 * math.sqrt(m / a0) * i / 35
            E, _ = branch_E(p, eta, z0, tau, a0, m)
            sup = max(sup, abs(E))
        b = per_branch_bound(pc, N, k, m, a0, kappa)
        worst = max(worst, float(sup) / b)
        rows.append(dict(a0=a0, m=m, N=N, k=k, sup_E=float(sup), bound=b))
    check("E6_per_branch_theorem_bound", worst <= 1, branches=len(rows), max_ratio=f"{worst:.2e}",
          paper="14 branches, max ratio 2.4e-18")


def all_branches(N):
    """all (p, eta, Pi c) for given N."""
    out = []

    def comps(n):
        if n == 0:
            yield []
            return
        for f in range(1, n + 1):
            for rest in comps(n - f):
                yield [f] + rest

    for p in comps(N):
        def rec(i, eta, pc):
            if i == len(p):
                out.append((p, list(eta), pc))
                return
            for ii in range(p[i] + 1):
                rec(i + 1, eta + [p[i] - 2 * ii], pc * math.comb(p[i], ii) / 2 ** p[i])
        rec(0, [], 1.0)
    return out


def E7():
    mp.mp.dps = 90
    a0, kap = 1.0, 0.5
    res = {}
    ok = True
    for N in (1, 2):
        br = all_branches(N)
        vals = []
        for m in (6, 10, 14, 18):
            tau = kap / m
            tot = 0.0
            for (p, eta, pc) in br:
                sup = mp.mpf(0)
                for i in range(30):
                    z0 = 5 * math.sqrt(m / a0) * i / 29
                    E, _ = branch_E(p, eta, z0, tau, a0, m)
                    sup = max(sup, abs(E))
                tot += pc * float(sup)
            vals.append(tot)
        slopes = [math.log(vals[i + 1] / vals[i]) / 4 for i in range(3)]
        res[f"N{N}"] = dict(m=[6, 10, 14, 18], sum_sup=[f"{v:.3e}" for v in vals], slopes_per_m=[round(x, 3) for x in slopes])
        ok = ok and all(x < -0.5 for x in slopes)
    check("E7_exponential_decay_in_m", ok, paper="slopes -4.4...-5.1 (N=1), -3.6...-4.3 (N=2)",
          **{k: v["slopes_per_m"] for k, v in res.items()})




if __name__ == "__main__":
    for f in (E1, E2, E3, E4, E5, E6, E7):
        f()
    ok = all(CHECKS.values())
    print(f"elapsed {time.time() - T0:.1f} s")
    print(f"all checks passed: {ok}")
    sys.exit(0 if ok else 1)
