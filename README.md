# Chernoff approximations on $UC_b(\mathbb R)$: Remizov's Problem 30

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25173377.svg)](https://doi.org/10.5281/zenodo.25173377)

Author: Dmitry Serikov (dmitry.serikoff@gmail.com) · Repository: https://github.com/dimaq12/chernoff-problem30-rates · Zenodo DOI: [10.5281/zenodo.25173377](https://doi.org/10.5281/zenodo.25173377) (all versions: [10.5281/zenodo.25173376](https://doi.org/10.5281/zenodo.25173376))

Lean 4 formalisation accompanying the paper
[*Chernoff approximations on $UC_b$: an impossibility theorem for finite-reading schemes and an exponential rate for a model class of coefficients*](paper/chernoff_problem30_rates.pdf) ([Russian edition](paper/chernoff_problem30_rates_ru.pdf)).

Let $(Lf)(x) = a(x) f''(x) + b(x) f'(x) + c(x) f(x)$ on the Banach space $UC_b(\mathbb R)$ with the
uniform norm, $a(x) \ge a_0 > 0$. Problem 30 of Madou, Remizov and Vafadar (arXiv:2410.00416) asks
for an explicit Chernoff function $(S(t))_{t \ge 0}$ such that $S(t/n)^n f \to e^{tL} f$ at least
geometrically in $n$ on a dense subspace, or for a proof that this is impossible in a meaningful
setting. *Negative side:* if the scheme reads the potential $c$ only through finitely many,
possibly adaptively chosen, point values, then for every dense subspace $D$ chosen before $c$ and
every rate $\psi(n) \to 0$ there are $c$ with $\|c\|_\infty \le 1/2$ and $f \in D$ for which the
error is not $O(\psi(n))$. This is formalised for the semigroup $e^{t(\partial^2 + c)}$ constructed
by the Dyson series, including its semigroup law, global Lipschitz smoothing in $x$ for $t > 0$
(hence invariance of $UC_b(\mathbb R)$), and its extension to a strongly continuous semigroup of
bounded linear operators on $UC_b(\mathbb R)$ with norm at most $e^t$ (for $\|c\|_\infty \le 1$). *Positive side:* for $a = a_0 + \varepsilon\cos x$,
$b = c = 0$, $|\varepsilon|\le 5\cdot10^{-4}a_0\min(1,\sqrt{a_0})$, an explicit family $S(\tau)$ of growing order (strongly continuous at $\tau=0$ and
piecewise constant in $m(\tau)=\lfloor\kappa/\tau\rfloor$ for $\tau>0$, with jumps at
$\tau=\kappa/k$ for integers $k\ge 5$) converges at the rate
$C n^{5/2} 2^{-\kappa n/t}$; the abstract assembly layer of this proof is formalised, the
Fourier/Hermite–Genocchi estimates are proved in the paper.

## Main results

| Result | Lean declaration |
|---|---|
| impossibility for finite-reading schemes, dense $D$ fixed before $c$ | `RemizovProblem30HeatInputs.exists_ucb_coeff_not_rate_dense` |
| abstract impossibility theorem | `RemizovProblem30Core.exists_coeff_not_rate` |
| semigroup law of the Dyson semigroup | `RemizovProblem30SemigroupLaw.heatSG_add` |
| global Lipschitz smoothing in $x$ for $t > 0$ | `RemizovProblem30UCbSemigroup.lipschitzWith_heatSG` |
| invariance of $UC_b(\mathbb R)$ | `RemizovProblem30UCbSemigroup.heatSGBounded_mem_ucb` |
| semigroup law on $UC_b(\mathbb R)$ (bounded linear operators, $\|c\|_\infty\le1$) | `RemizovProblem30UCbSemigroup.heatSGUCb_add` |
| strong continuity ($C_0$) on $UC_b(\mathbb R)$ ($\|c\|_\infty\le1$) | `RemizovProblem30UCbSemigroup.tendsto_heatSGUCb_zero` |
| generator: $t^{-1}(e^{tL_c}f-f)\to f''+cf$ in $UC_b(\mathbb R)$ for $f \in C^2_{ucb}$, i.e. $C^2_{ucb}\subseteq D(A_c)$ ($c \in UC_b$, $\|c\|_\infty\le 1$) | `RemizovProblem30Generator.tendsto_heatSGUCb_generator_ucb` |
| impossibility together with semigroup law, $C_0$ and generator of the defeating coefficient | `RemizovProblem30Generator.exists_ucb_coeff_not_rate_dense_with_generator` |
| extrapolation analyticity threshold $h_*=\pi^2/(4t\xi^2)$ for Remizov's function | `ChernoffProductNotes.RemizovExtrapolationThreshold.analyticAt_log_symbol_div` |
| band-limited positivity iff $n>4tK^2/\pi^2$ | `ChernoffProductNotes.RemizovExtrapolationThreshold.chernoff_product_threshold_iff` |
| rate sets are everything or meagre | `RemizovProblem30Partial.rateSet_eq_univ_or_isMeagre` |
| superfast rates force infinite tangency (for families with asymptotic jets on a smooth invariant domain) | `ChernoffProductNotes.ChernoffSuperfastTangencyUnbounded.superfast_forces_infinite_tangency` |
| sharp rate of fixed-depth Richardson extrapolation | `ChernoffProductNotes.ChernoffSuperfastTangency.richardson_exact_rate` |
| assembly layer of the positive result | `RemizovProblem30Positive.one_step_assembly` |
| exponential-depth assembly | `RemizovProblem30ExpLayer.one_step_assembly_exp` |
| passage from one-step defect to $q^{-n}$ | `RemizovProblem30ExpLayer.exp_rate_geometric_q` |
| rate $n^{-2}$ of a three-point function | `ChernoffProductNotes.UniformShifts.vedenin_hypothesis1_trig` |

Declarations are given by their full names; the modules for Problem 30 use the top-level
namespaces `RemizovProblem30Core`, `RemizovProblem30HeatInputs`, etc. The appendix of the paper
lists the module and declarations of every statement marked "Lean". For $c\in UC_b(\mathbb R)$ with
$\|c\|_\infty\le 1$ (the range in which `heatSGUCb` is the Dyson semigroup) Lean proves
$C^2_{ucb}\subseteq D(A_c)$ and $A_cf=f''+cf$ there, where
$C^2_{ucb}=\{f\in C^2: f,f''\in UC_b\}$. The reverse inclusion, giving $D(A_c)=C^2_{ucb}$ (no
closure needed), and the core property of $C_b^\infty$ are proved on paper.

## Building

The library uses Lean `leanprover/lean4:v4.36.0` and Mathlib (`v4.36.0`, pinned in `lake-manifest.json`), together with the package FracLap (pinned commit).

```
lake exe cache get && lake build
```

The axiom audit prints the axioms of every public theorem and definition of the library:

```
lake env lean AxiomAudit.lean
```

All 764 entries depend at most on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`; there is no `sorry` and no use of `native_decide` (`Lean.ofReduceBool`).

## Contents

| Path | Description |
|---|---|
| `ChernoffProductNotes/` | Lean 4 library, 18 modules (namespace `ChernoffProductNotes`) |
| `ChernoffProductNotes.lean` | root file importing all modules |
| `AxiomAudit.lean` | `#print axioms` for every public declaration |
| `scripts/` | Python scripts reproducing the numerical experiments of the paper (see `scripts/README.md`) |
| `paper/chernoff_problem30_rates.tex`, `.pdf` (`_ru.tex`, `_ru.pdf`) | the paper (English and Russian editions) |

The modules are the minimal set closed under `import` containing the modules cited in the
paper.

## License

Apache License 2.0, see `LICENSE`.
