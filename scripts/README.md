# Numerical experiments: Chernoff approximations on UC_b (Problem 30)

These scripts reproduce Experiments N1 to N6 in the section "Numerical experiments" of the paper
*Chernoff approximations on UC_b: an impossibility theorem for finite-reading schemes and an
exponential rate for a model class of coefficients*.

The experiments only illustrate the results. None of the paper's proofs depends on them.

Each script prints the value it computes next to the value the paper reports. It then prints
PASS/FAIL lines for internal consistency checks and ends with `all checks passed: True`. The exit
status is 0 exactly when all checks pass. Random seeds are fixed.

## Running the scripts

```
pip install -r requirements.txt
python3 exp_n1_growing_order.py          # default mode
python3 exp_n1_growing_order.py --full   # full parameter set reported in the paper (slow)
```

Default mode runs a reduced subset that finishes in about a minute on a laptop. Where the full
computation takes much longer, it is behind `--full`. Running times below are for default mode on
a single laptop core.

## Scripts

| script | paper item | expected key output (default mode) | time |
|---|---|---|---|
| `exp_n1_growing_order.py` | Experiment N1: growing order inside one step, stability and rate | Symbol suprema for the shift base 2.00, 4.93, 13.4, 43, 142, 1243, 12670 (m = 2..10). Lattice base 1, 2.07, 3.60, 6.85, 13.2. Shift-base spectral radii 1.37, 1.45, 1.47. Frozen-Gaussian errors 8.9e-2, 4.1e-3, 1.6e-4, 8.2e-6, ~6e-9 (n = 2..12). Operator-norm errors 2.1e-1, 3.0e-2, 4.3e-4, 2.5e-6, ~1.1e-7 | 15 s |
| `exp_n2_one_step_defect.py` | Experiment N2: the one-step defect and half-order scaling (table) | Slopes 0.502 / 0.499 / 0.494 / 0.108 / 0.071. Rescaled constants 0.9560 vs 0.9550 and 0.3688 vs 0.3693. j-step ratios in [0.98, 1.03]. theta_m/m in [0.40, 0.54]. beta-1 in [0.15, 0.56] | 60 s |
| `exp_n3_dyson_l2.py` | Experiment N3: L^2 Dyson bounds and rates for a = a0 + eps cos x | Dyson ratio <= 0.65. L^2 rate table, e.g. eps = 0.3: 8.8e-3, 3.9e-5, 3.4e-10, 9.6e-16, 5.3e-22 (n = 2..16). Power bound <= 1.011. `--full` adds n = 20 and sublinear depth rules | 45 s |
| `exp_n4_ucb_weyl.py` | Experiment N4: the UC_b theorem and the Weyl variant (table) | UC_b table (left, R^sharp, plain Weyl) up to n = 8; `--full` goes to n = 12 and the cube-root rule to n = 32. One-step exponents 0.497 / 0.494 / 0.988 / 1.012. Dyson norms <= 2.3% of the bound | 60 s |
| `exp_n5_general_coefficients.py` | Experiment N5: general coefficient classes (table and items) | All twelve table rows at n = 4 and 8, e.g. cos x, eps = 0.3: 5.75e-5, 4.70e-10. Cube-root rule at n = 32: 6.3e-11, 1.1e-12, 4.5e-8. Lemma margins 2.1, >= 2e7 and 2.6. `--full` computes n up to 16 at 34 digits, the K vs K+3 window checks and the long-jump analysis (several hours) | 45 s |
| `exp_n6_resonance_free_branch.py` | Experiment N6: the resonance-free branch bound (checks E1-E7) | E1 0.9996 / 0.37 / G_pi = 3.2835. E2 6.2e-8. E3 2.1e-7. E4 2.5e-10. E5 7.1e-5. E6 2.4e-18. E7 slopes -4.4..-5.1 (N = 1) and -3.6..-4.3 (N = 2) | 10 s |

## Notes on agreement with the paper

- In N1, a few values sit at the double-precision round-off floor: the operator-norm error at
  n = 16 and the work-precision point for W <= 3000. Their last digits depend on the BLAS
  summation order, so these are checked to within a factor of 2.
- In default mode, N5 uses long-double arithmetic for the n = 4 and n = 8 entries. The n = 12 and
  n = 16 entries, the entries marked with a dagger, the window-limited lower bounds and the
  slopes are reproduced only with `--full`.
- In N3 and N4, the paper's quoted ranges of slopes and UC_b/L^2 ratios cover all runs, including
  some outside the printed tables. Default mode reproduces the table entries.
