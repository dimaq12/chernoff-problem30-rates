import Mathlib
import ChernoffProductNotes.ChernoffSuperfastTangency
import ChernoffProductNotes.RemizovProblem30Partial

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false
set_option linter.unusedVariables false

/-!
# The rigorous core of a two-sided answer to Remizov's Problem 30

Remizov's Problem 30 (arXiv:2410.00416, pp. 21–24) asks for Chernoff approximations
`S(t/n)ⁿ` of `e^{tL}`, `L = a∂² + b∂ + c` on `UC_b(ℝ)` with *arbitrary* `UC_b` coefficients,
converging at a geometric rate, or a proof that this is impossible in a meaningful setting.
This file collects the parts of the two-sided answer that are pure (functional) analysis or
combinatorics; the PDE inputs enter as explicit hypotheses.

## Part A: impossibility for finite-reading schemes (diagonal sign-choice construction)

Coefficients range over `α →ᵇ ℝ` (sup norm; for `α = ℝ` this contains `UC_b`-type potentials,
and all bumps used below are Lipschitz, so the construction can be run inside `UC_b` as well).
`T c` is the "truth" (think `(e^{tL_c}1)(0)` with `L_c = ∂² + c`) and `Y n c` the scheme output
(think `(S_c(t/n)ⁿ1)(0)`).

* `exists_coeff_not_rate` (abstract): assume
  - finite reading: `Y n c'` = `Y n c` whenever `c'` agrees with `c` on a finite set `Q n c`;
  - bumps: for `‖c‖ ≤ 1/2`, a finite `U` and `0 < ε ≤ 1/4` there is `φ`, `‖φ‖ ≤ ε`, `φ = 0` on
    `U`, with `T(c+φ) − T(c−φ) ≥ 2γ₁ε`;
  - Lipschitz: `|T c − T c'| ≤ γ₂ ‖c − c'‖` on the unit ball.
  Then for every `ψ > 0`, `ψ → 0` there is `c`, `‖c‖ ≤ 1/2`, with
  `limsup |T c − Y n c| / ψ n = ∞` (`∀ M, ∃ᶠ n, M ψ n < |T c − Y n c|`), hence the error is not
  `O(ψ)` (`exists_coeff_not_isBigO`).
* `AdaptiveQuery`, `AdaptiveQuery.eval_congr`, `finiteReading_of_adaptive`: adaptively chosen
  point evaluations (each query point may depend on all values read before) give the
  finite-reading hypothesis with `Q n c` = the points actually visited on input `c`.
* Concrete bumps on `ℝ` (`bump`): `φ = ε · plateau · ∏_{u∈U} min(1, |x−u|/r)`, piecewise linear in
  each factor, `0 ≤ φ ≤ ε`, `φ = 0` on `U` and outside `(−1,1)`, and
  `∫_{[−1,1]} φ ≥ ε` for `r = 1/(4(#U+1))` (`exists_bump`).
* `exists_coeff_not_rate_real`: the concrete version on `ℝ →ᵇ ℝ` whose bump hypothesis is
  the Duhamel/heat-kernel inequality `T(c+φ) − T(c−φ) ≥ 2γ₁ ∫_{[−1,1]} φ` for
  `0 ≤ φ ≤ 1/4` supported in `[−1,1]`.
* `heatGammaOne t = √t e^{−t−1/(2t)}/(8√π)`, `heatGammaTwo t = (3/2) t e^t` and
  `exists_coeff_not_rate_heat`: the version with these explicit constants.

  *Analytic origin of the constants (not formalized).* For `L_c = ∂² + c`, `‖c‖ ≤ 1`, Duhamel's
  formula `e^{tL_{c₂}} − e^{tL_{c₁}} = ∫₀ᵗ e^{(t−s)L_{c₂}}(c₂ − c₁)e^{sL_{c₁}} ds`, positivity of
  the Feynman–Kac semigroups, `e^{sL_c}1 ≥ e^{−s}` and the heat-kernel lower bound
  `p_s(y) ≥ e^{−1/(4s)}/√(4πs)` for `|y| ≤ 1` give the lower bound with `γ₁`; the
  Lipschitz bound with `γ₂` follows from Duhamel and `‖e^{sL_c}‖ ≤ e^{s}`.

## Part B: factorial cancellation for order-one Richardson weights

`rich1Weight m j = (−1)^{m−j} j^m / (j! (m−j)!)`, `j = 1, …, m`:
* `sum_rich1Weight`: `∑ c_j = 1`;
* `sum_rich1Weight_mul_inv_pow`: `∑ c_j j^{−k} = 0` for `1 ≤ k ≤ m − 1` (forward differences);
* `sum_abs_rich1Weight_mul_inv_pow_self`: `∑ |c_j| j^{−m} = (2^m − 1)/m!`;
* `richardsonWeight_Icc_one_eq_rich1Weight`: these are the Lagrange weights at `0` in the
  variable `1/n` (`richardsonWeight` with `p = 1`).

## Part C: conditional geometric convergence (abstract Banach algebra)

* (C1) `norm_pow_le_exp_of_defect`, `chernoff_power_bound`: `‖S(τ) − U(τ)‖ ≤ Λτ`,
  `‖U(τ)‖ ≤ e^{ωτ}` (`ω, Λ ≥ 0`) give `‖S(τ)^k‖ ≤ e^{(ω+Λ)kτ}`.
* (C2) `richardson_combination_error`: an expansion
  `R_j = u + ∑_{k=1}^{m−1}(τ/j)^k E_k + Rem_j`, `‖Rem_j‖ ≤ CΓ^m m!(τ/j)^m` gives
  `‖∑ c_j R_j − u‖ ≤ C(2Γτ)^m`.
* (C3) `richardson_combination_error_exceptional`: if for `j` in an exceptional set `J₀` the
  actual `R_j` differs from the formal expansion `P_j` by at most `B`, the error is
  `≤ C(2Γτ)^m + B ∑_{J₀}|c_j|`; `richardson_combination_error_exceptional'` is the variant with
  `‖R_j − u‖ ≤ B` and `‖P_j − u‖ ≤ B'` (cost `B + B'`).  (With only `‖R_j − u‖ ≤ B` and no
  control of `P_j − u` the cancellation of the `E_k` is lost, so some such term is needed.)
* (C4) `chernoff_telescoping`: `‖S(t/n)ⁿ − U(t)‖ ≤ n e^{(ω+Λ)t} ‖S(t/n) − U(t/n)‖`.
* (C5) `chernoff_rate_of_defect`, `chernoff_geometric_rate`,
  `chernoff_geometric_rate_of_depth`: a one-step defect `≤ τ q^{−1/τ}` (e.g. obtained from
  `C(2Γτ)^{m(τ)} ≤ τ q^{−1/τ}` by a choice of depth `m(τ)`) gives
  `‖S(t/n)ⁿ − U(t)‖ ≤ t e^{(ω+1)t} q^{−n/t}`, a geometric rate in the number of factors.
-/

namespace RemizovProblem30Core

open Filter Topology Set Finset BoundedContinuousFunction

/-! ## Part B. Order-one Richardson weights -/

section Weights

/-- Order-one Richardson weights at the nodes `1, …, m`:
`c_j = (−1)^{m−j} j^m / (j! (m−j)!)`. -/
noncomputable def rich1Weight (m j : ℕ) : ℝ :=
  (-1) ^ (m - j) * (j : ℝ) ^ m / ((j.factorial : ℝ) * ((m - j).factorial : ℝ))

lemma Icc_one_eq_Ico (m : ℕ) : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

/-- Sums over `range (m+1)` split as the `0`-term plus the sum over `1, …, m`. -/
lemma sum_range_succ_eq_zero_add_Icc (m : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (m + 1), f j = f 0 + ∑ j ∈ Finset.Icc 1 m, f j := by
  rw [Finset.range_eq_Ico, Icc_one_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]

/-- `∑_{j=0}^{m} (−1)^{m−j} C(m,j) j^p = Δ^m (x^p)(0)`. -/
lemma sum_alt_choose_pow_eq_fwdDiff (m p : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * (j : ℝ) ^ p
      = (fwdDiff 1)^[m] (fun r : ℝ => r ^ p) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [zsmul_eq_mul, nsmul_eq_mul]

lemma sum_alt_choose_pow_of_lt {m p : ℕ} (h : p < m) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * (j : ℝ) ^ p = 0 := by
  rw [sum_alt_choose_pow_eq_fwdDiff, fwdDiff_iter_pow_eq_zero_of_lt h]; rfl

lemma sum_alt_choose_pow_self (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * (j : ℝ) ^ m
      = (m.factorial : ℝ) := by
  rw [sum_alt_choose_pow_eq_fwdDiff, fwdDiff_iter_eq_factorial]; rfl

lemma rich1Weight_mul_inv_pow {m j : ℕ} (k : ℕ) (hj : j ≤ m) (hj1 : 1 ≤ j) (hk : k ≤ m) :
    rich1Weight m j * ((j : ℝ) ^ k)⁻¹
      = (-1) ^ (m - j) * (m.choose j : ℝ) * (j : ℝ) ^ (m - k) / (m.factorial : ℝ) := by
  have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have h1 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have h2 : ((m - j).factorial : ℝ) ≠ 0 := by exact_mod_cast (m - j).factorial_ne_zero
  have h3 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hpow : (j : ℝ) ^ m = (j : ℝ) ^ (m - k) * (j : ℝ) ^ k := by
    rw [← pow_add]; congr 1; omega
  rw [rich1Weight, Nat.cast_choose ℝ hj, hpow]
  field_simp

/-- The weighted moments `∑_{j=1}^m c_j j^{−k}`, `k ≤ m − 1`, as forward differences. -/
lemma sum_rich1Weight_mul_inv_pow_eq {m k : ℕ} (hk : k + 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 m, rich1Weight m j * ((j : ℝ) ^ k)⁻¹
      = (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * (j : ℝ) ^ (m - k))
          / (m.factorial : ℝ) := by
  rw [sum_range_succ_eq_zero_add_Icc, add_div, Finset.sum_div]
  have h0 : (-1 : ℝ) ^ (m - 0) * (m.choose 0 : ℝ) * ((0 : ℕ) : ℝ) ^ (m - k) = 0 := by
    rw [Nat.cast_zero, zero_pow (by omega), mul_zero]
  rw [h0, zero_div, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
  exact rich1Weight_mul_inv_pow k hjm hj1 (by omega)

/-- `∑_{j=1}^m c_j = 1`. -/
theorem sum_rich1Weight {m : ℕ} (hm : 1 ≤ m) : ∑ j ∈ Finset.Icc 1 m, rich1Weight m j = 1 := by
  have h := sum_rich1Weight_mul_inv_pow_eq (m := m) (k := 0) (by omega)
  simp only [pow_zero, inv_one, mul_one, Nat.sub_zero] at h
  rw [h, sum_alt_choose_pow_self]
  have : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  field_simp

/-- `∑_{j=1}^m c_j j^{−k} = 0` for `1 ≤ k ≤ m − 1`. -/
theorem sum_rich1Weight_mul_inv_pow {m k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 m, rich1Weight m j * ((j : ℝ) ^ k)⁻¹ = 0 := by
  rw [sum_rich1Weight_mul_inv_pow_eq hk, sum_alt_choose_pow_of_lt (by omega), zero_div]

/-- `∑_{j=1}^m |c_j| j^{−m} = (2^m − 1)/m!`. -/
theorem sum_abs_rich1Weight_mul_inv_pow_self (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, |rich1Weight m j| * ((j : ℝ) ^ m)⁻¹
      = ((2 : ℝ) ^ m - 1) / (m.factorial : ℝ) := by
  have hterm : ∀ j ∈ Finset.Icc 1 m,
      |rich1Weight m j| * ((j : ℝ) ^ m)⁻¹ = (m.choose j : ℝ) / (m.factorial : ℝ) := by
    intro j hj
    obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    have hjR : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have h1 : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
    have h2 : (0 : ℝ) < ((m - j).factorial : ℝ) := by exact_mod_cast (m - j).factorial_pos
    have h3 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    rw [rich1Weight, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos hjR m), abs_of_pos (mul_pos h1 h2), Nat.cast_choose ℝ hjm]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  congr 1
  have hsum := Nat.sum_range_choose m
  have hcast : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) = (2 : ℝ) ^ m := by
    exact_mod_cast hsum
  rw [sum_range_succ_eq_zero_add_Icc] at hcast
  simp only [Nat.choose_zero_right, Nat.cast_one] at hcast
  linarith

/-- The order-one weights are the Lagrange weights at `0` in the variable `1/n` for the nodes
`1, …, m`. -/
theorem richardsonWeight_Icc_one_eq_rich1Weight (m j : ℕ) (hj : j ∈ Finset.Icc 1 m) :
    ChernoffProductNotes.ChernoffSuperfastTangency.richardsonWeight (Finset.Icc 1 m)
      (ChernoffProductNotes.ChernoffSuperfastTangency.nodeVar id 1) j = rich1Weight m j := by
  obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj1
  have hfac : ∀ i ∈ (Finset.Icc 1 m).erase j,
      Polynomial.eval 0 (Lagrange.basisDivisor
        (ChernoffProductNotes.ChernoffSuperfastTangency.nodeVar id 1 j)
        (ChernoffProductNotes.ChernoffSuperfastTangency.nodeVar id 1 i))
        = (j : ℝ) / ((j : ℝ) - i) := by
    intro i hi
    obtain ⟨hij, hi'⟩ := Finset.mem_erase.mp hi
    have hi1 := (Finset.mem_Icc.mp hi').1
    have hiR : (0 : ℝ) < i := by exact_mod_cast hi1
    have hne : (j : ℝ) - i ≠ 0 := by
      intro h; exact hij (by exact_mod_cast (sub_eq_zero.mp h).symm)
    have hne' : (j : ℝ)⁻¹ - (i : ℝ)⁻¹ ≠ 0 := by
      intro h; apply hne
      have h2 : (j : ℝ)⁻¹ = (i : ℝ)⁻¹ := sub_eq_zero.mp h
      rw [inv_inj] at h2; rw [h2, sub_self]
    have hne'' : (i : ℝ) - j ≠ 0 := fun h => hne (by linear_combination -h)
    simp only [Lagrange.basisDivisor, ChernoffProductNotes.ChernoffSuperfastTangency.nodeVar, id,
      pow_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    field_simp
    ring
  rw [ChernoffProductNotes.ChernoffSuperfastTangency.richardsonWeight, Lagrange.basis,
    ← Polynomial.coe_evalRingHom, map_prod]
  simp only [Polynomial.coe_evalRingHom]
  rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_erase_of_mem hj, Nat.card_Icc,
    ChernoffProductNotes.ChernoffSuperfastTangency.prod_Icc_erase_sub j hj1 m hjm, rich1Weight]
  have h1 : ((m - j).factorial : ℝ) ≠ 0 := by exact_mod_cast (m - j).factorial_ne_zero
  have h2 : ((j - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (j - 1).factorial_ne_zero
  have hfl : (j.factorial : ℝ) = j * ((j - 1).factorial : ℝ) := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp [Nat.factorial_succ]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show k + 1 + 1 - 1 - 1 = k by omega, hfl,
    show (j : ℝ) ^ (k + 1) = (j : ℝ) ^ k * (j : ℝ) by ring]
  have hsq : (-1 : ℝ) ^ ((k + 1 - j) * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
  have hjne : (j : ℝ) ≠ 0 := hjR.ne'
  field_simp
  rw [← pow_mul, hsq]

end Weights

/-! ## Part A. Impossibility for finite-reading schemes -/

section Impossibility

variable {α : Type*} [TopologicalSpace α]

/-- One step of the sign-choice construction: from a bump `φ` vanishing on `U` one of `c ± φ`
moves the truth `T` away from any given value `y` by at least `γ₁ ε`. -/
lemma impossibility_one_step (T : (α →ᵇ ℝ) → ℝ) {γ₁ : ℝ}
    (hbump : ∀ c : α →ᵇ ℝ, ‖c‖ ≤ 1 / 2 → ∀ (U : Finset α) (ε : ℝ), 0 < ε → ε ≤ 1 / 4 →
      ∃ φ : α →ᵇ ℝ, ‖φ‖ ≤ ε ∧ (∀ x ∈ U, φ x = 0) ∧ 2 * γ₁ * ε ≤ T (c + φ) - T (c - φ))
    (c : α →ᵇ ℝ) (hc : ‖c‖ ≤ 1 / 2) (U : Finset α) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    (y : ℝ) :
    ∃ c' : α →ᵇ ℝ, ‖c' - c‖ ≤ ε ∧ (∀ x ∈ U, c' x = c x) ∧ γ₁ * ε ≤ |T c' - y| := by
  obtain ⟨φ, hφn, hφU, hφT⟩ := hbump c hc U ε hε hε'
  by_cases h : γ₁ * ε ≤ |T (c + φ) - y|
  · refine ⟨c + φ, by simpa using hφn, fun x hx => ?_, h⟩
    simp [hφU x hx]
  · refine ⟨c - φ, by simpa using hφn, fun x hx => ?_, ?_⟩
    · simp [hφU x hx]
    · push Not at h
      have h1 := (abs_lt.mp h).2
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      linarith

/-- **Impossibility (abstract form).** Let the scheme output `Y n c` depend on `c` only through
the finitely many values `c|_{Q n c}`, let bumps vanishing on any finite set separate the truth
`T` by `2γ₁ε`, and let `T` be `γ₂`-Lipschitz on the unit ball. Then for every rate `ψ → 0` there is
a coefficient `c`, `‖c‖ ≤ 1/2`, with `limsup_n |T c − Y n c| / ψ n = ∞`. -/
theorem exists_coeff_not_rate
    (T : (α →ᵇ ℝ) → ℝ) (Y : ℕ → (α →ᵇ ℝ) → ℝ) (Q : ℕ → (α →ᵇ ℝ) → Finset α)
    (hQ : ∀ n c c', (∀ x ∈ Q n c, c' x = c x) → Y n c' = Y n c)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 ≤ γ₂)
    (hbump : ∀ c : α →ᵇ ℝ, ‖c‖ ≤ 1 / 2 → ∀ (U : Finset α) (ε : ℝ), 0 < ε → ε ≤ 1 / 4 →
      ∃ φ : α →ᵇ ℝ, ‖φ‖ ≤ ε ∧ (∀ x ∈ U, φ x = 0) ∧ 2 * γ₁ * ε ≤ T (c + φ) - T (c - φ))
    (hlip : ∀ c c' : α →ᵇ ℝ, ‖c‖ ≤ 1 → ‖c'‖ ≤ 1 → |T c - T c'| ≤ γ₂ * ‖c - c'‖)
    (ψ : ℕ → ℝ) (hψ : ∀ n, 0 < ψ n) (hψ0 : Tendsto ψ atTop (𝓝 0)) :
    ∃ c : α →ᵇ ℝ, ‖c‖ ≤ 1 / 2 ∧ ∀ M : ℝ, ∃ᶠ n in atTop, M * ψ n < |T c - Y n c| := by
  classical
  -- the geometric ratio of the bump heights
  obtain ⟨θ, hθpos, hθhalf, hθγ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ 4 * θ * γ₂ ≤ γ₁ := by
    refine ⟨min (1 / 2) (γ₁ / (4 * (γ₂ + 1))), lt_min (by norm_num) (by positivity),
      min_le_left _ _, ?_⟩
    have h := min_le_right (1 / 2 : ℝ) (γ₁ / (4 * (γ₂ + 1)))
    set θ := min (1 / 2 : ℝ) (γ₁ / (4 * (γ₂ + 1)))
    have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hθ1 : θ < 1 := by linarith
  have hpowle : ∀ j : ℕ, θ ^ j ≤ 1 := fun j => pow_le_one₀ hθpos.le (by linarith)
  -- the times `n_j`
  have hNex : ∀ j : ℕ, ∃ n : ℕ, j ≤ n ∧ ψ n < γ₁ * θ ^ j / (8 * (j + 1)) := by
    intro j
    have hpos : 0 < γ₁ * θ ^ j / (8 * (j + 1)) := by positivity
    exact ((eventually_ge_atTop j).and (hψ0.eventually (gt_mem_nhds hpos))).exists
  choose N hNj hNψ using hNex
  -- the step map
  have hstep : ∀ (j : ℕ) (c : α →ᵇ ℝ) (U : Finset α), ∃ c' : α →ᵇ ℝ, ‖c‖ ≤ 1 / 2 →
      ‖c' - c‖ ≤ θ ^ j / 4 ∧ (∀ x ∈ U ∪ Q (N j) c, c' x = c x) ∧
      γ₁ * (θ ^ j / 4) ≤ |T c' - Y (N j) c| := by
    intro j c U
    by_cases hc : ‖c‖ ≤ 1 / 2
    · obtain ⟨c', h1, h2, h3⟩ := impossibility_one_step T hbump c hc (U ∪ Q (N j) c)
        (ε := θ ^ j / 4) (by positivity) (by linarith [hpowle j]) (Y (N j) c)
      exact ⟨c', fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨c, fun h => absurd h hc⟩
  choose next hnext using hstep
  -- the sequence of coefficients and of protected query sets
  obtain ⟨c, U, hc0, hU0, hcS, hUS⟩ : ∃ (c : ℕ → α →ᵇ ℝ) (U : ℕ → Finset α), c 0 = 0 ∧ U 0 = ∅ ∧
      (∀ j, c (j + 1) = next j (c j) (U j)) ∧ (∀ j, U (j + 1) = U j ∪ Q (N j) (c j)) := by
    let st : ℕ → (α →ᵇ ℝ) × Finset α := fun j => Nat.rec ((0 : α →ᵇ ℝ), (∅ : Finset α))
      (fun j s => (next j s.1 s.2, s.2 ∪ Q (N j) s.1)) j
    exact ⟨fun j => (st j).1, fun j => (st j).2, rfl, rfl, fun j => rfl, fun j => rfl⟩
  have hnorm : ∀ j, ‖c j‖ ≤ (1 - θ ^ j) / 2 := by
    intro j
    induction j with
    | zero => simp [hc0]
    | succ j ih =>
      have hcj : ‖c j‖ ≤ 1 / 2 := by linarith [pow_nonneg hθpos.le j]
      obtain ⟨h1, -, -⟩ := hnext j (c j) (U j) hcj
      rw [← hcS j] at h1
      have h2 : ‖c (j + 1)‖ ≤ ‖c j‖ + ‖c (j + 1) - c j‖ := by
        calc ‖c (j + 1)‖ = ‖c j + (c (j + 1) - c j)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have h3 : θ ^ (j + 1) = θ * θ ^ j := by ring
      have h4 : 0 ≤ θ ^ j := pow_nonneg hθpos.le j
      rw [h3]
      nlinarith
  have hhalf : ∀ j, ‖c j‖ ≤ 1 / 2 := fun j => by linarith [hnorm j, pow_nonneg hθpos.le j]
  have hinc : ∀ j, ‖c (j + 1) - c j‖ ≤ θ ^ j / 4 := fun j => by
    obtain ⟨h1, -, -⟩ := hnext j (c j) (U j) (hhalf j)
    rwa [← hcS j] at h1
  have hagree : ∀ j, ∀ x ∈ U (j + 1), c (j + 1) x = c j x := fun j x hx => by
    obtain ⟨-, h2, -⟩ := hnext j (c j) (U j) (hhalf j)
    rw [hcS j]; rw [hUS j] at hx; exact h2 x hx
  have hlow : ∀ j, γ₁ * (θ ^ j / 4) ≤ |T (c (j + 1)) - Y (N j) (c j)| := fun j => by
    obtain ⟨-, -, h3⟩ := hnext j (c j) (U j) (hhalf j)
    rwa [← hcS j] at h3
  have hUmono : ∀ j i, U j ⊆ U (j + i) := by
    intro j i
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      refine ih.trans ?_
      rw [← add_assoc, hUS]; exact Finset.subset_union_left
  have hstable : ∀ j i, ∀ x ∈ U j, c (j + i) x = c j x := by
    intro j i
    induction i with
    | zero => intro x _; rfl
    | succ i ih =>
      intro x hx
      rw [← add_assoc, hagree (j + i) x ((hUmono j (i + 1)) hx), ih x hx]
  -- the limit coefficient
  have hu : ∀ j, dist (c j) (c (j + 1)) ≤ 1 / 4 * θ ^ j := fun j => by
    rw [dist_comm, dist_eq_norm]; linarith [hinc j]
  have hcauchy : CauchySeq c := cauchySeq_of_le_geometric θ (1 / 4) hθ1 hu
  obtain ⟨cs, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hdist : ∀ j, dist (c j) cs ≤ 1 / 4 * θ ^ j / (1 - θ) :=
    dist_le_of_le_geometric_of_tendsto θ (1 / 4) hθ1 hu hlim
  have hcs_norm : ‖cs‖ ≤ 1 / 2 :=
    le_of_tendsto' ((continuous_norm.tendsto cs).comp hlim) hhalf
  have hcs_eq : ∀ j, ∀ x ∈ U j, cs x = c j x := by
    intro j x hx
    have h1 : Tendsto (fun i => c i x) atTop (𝓝 (cs x)) :=
      ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.tendsto cs).comp hlim
    have h2 : Tendsto (fun i => c i x) atTop (𝓝 (c j x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop j] with i hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
      exact (hstable j k x hx).symm
    exact tendsto_nhds_unique h1 h2
  have hYeq : ∀ j, Y (N j) cs = Y (N j) (c j) := fun j => by
    refine hQ _ _ _ fun x hx => ?_
    have hx' : x ∈ U (j + 1) := by rw [hUS j]; exact Finset.mem_union_right _ hx
    rw [hcs_eq (j + 1) x hx', hagree j x hx']
  have herr : ∀ j, γ₁ * θ ^ j / 8 ≤ |T cs - Y (N j) cs| := by
    intro j
    have hL := hlip cs (c (j + 1)) (by linarith) (by linarith [hhalf (j + 1)])
    have hd : ‖cs - c (j + 1)‖ ≤ θ ^ (j + 1) / 2 := by
      rw [← dist_eq_norm, dist_comm]
      refine (hdist (j + 1)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg hθpos.le (j + 1)]
    have h4 : 0 ≤ θ ^ j := pow_nonneg hθpos.le j
    have hγ : γ₂ * ‖cs - c (j + 1)‖ ≤ γ₁ * θ ^ j / 8 := by
      calc γ₂ * ‖cs - c (j + 1)‖ ≤ γ₂ * (θ ^ (j + 1) / 2) := by gcongr
        _ = (4 * θ * γ₂) * θ ^ j / 8 := by ring
        _ ≤ γ₁ * θ ^ j / 8 := by gcongr
    have h5 := hlow j
    rw [hYeq j]
    have h6 : |T (c (j + 1)) - Y (N j) (c j)|
        ≤ |T cs - Y (N j) (c j)| + |T cs - T (c (j + 1))| := by
      calc |T (c (j + 1)) - Y (N j) (c j)|
          = |(T cs - Y (N j) (c j)) - (T cs - T (c (j + 1)))| := by ring_nf
        _ ≤ _ := abs_sub _ _
    linarith
  refine ⟨cs, hcs_norm, fun M => ?_⟩
  rw [Filter.frequently_atTop]
  intro a
  set j := max a ⌈M⌉₊ with hj
  refine ⟨N j, (le_max_left a _).trans (hNj j), ?_⟩
  have hMj : M ≤ (j : ℝ) + 1 := by
    have : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have : (⌈M⌉₊ : ℝ) ≤ j := by exact_mod_cast le_max_right a _
    linarith
  have hψn := hψ (N j)
  have h1 : M * ψ (N j) ≤ ((j : ℝ) + 1) * ψ (N j) := by gcongr
  have h2 : ((j : ℝ) + 1) * ψ (N j) < γ₁ * θ ^ j / 8 := by
    have := hNψ j
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith
  linarith [herr j]

/-- The error of the scheme at the coefficient of `exists_coeff_not_rate` is not `O(ψ)`. -/
theorem exists_coeff_not_isBigO
    (T : (α →ᵇ ℝ) → ℝ) (Y : ℕ → (α →ᵇ ℝ) → ℝ) (Q : ℕ → (α →ᵇ ℝ) → Finset α)
    (hQ : ∀ n c c', (∀ x ∈ Q n c, c' x = c x) → Y n c' = Y n c)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 ≤ γ₂)
    (hbump : ∀ c : α →ᵇ ℝ, ‖c‖ ≤ 1 / 2 → ∀ (U : Finset α) (ε : ℝ), 0 < ε → ε ≤ 1 / 4 →
      ∃ φ : α →ᵇ ℝ, ‖φ‖ ≤ ε ∧ (∀ x ∈ U, φ x = 0) ∧ 2 * γ₁ * ε ≤ T (c + φ) - T (c - φ))
    (hlip : ∀ c c' : α →ᵇ ℝ, ‖c‖ ≤ 1 → ‖c'‖ ≤ 1 → |T c - T c'| ≤ γ₂ * ‖c - c'‖)
    (ψ : ℕ → ℝ) (hψ : ∀ n, 0 < ψ n) (hψ0 : Tendsto ψ atTop (𝓝 0)) :
    ∃ c : α →ᵇ ℝ, ‖c‖ ≤ 1 / 2 ∧ ¬ (fun n => T c - Y n c) =O[atTop] ψ := by
  obtain ⟨c, hc, hf⟩ := exists_coeff_not_rate T Y Q hQ hγ₁ hγ₂ hbump hlip ψ hψ hψ0
  refine ⟨c, hc, fun hO => ?_⟩
  obtain ⟨M, hM⟩ := hO.bound
  obtain ⟨n, hn1, hn2⟩ := ((hf M).and_eventually hM).exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hψ n)] at hn2
  linarith

end Impossibility

/-! ### Adaptive point queries -/

/-- An adaptive algorithm making `depth` point evaluations of a function `α → ℝ`: the next query
point is a function of all values read so far, and so is the output. -/
structure AdaptiveQuery (α : Type*) where
  /-- number of point evaluations -/
  depth : ℕ
  /-- next query point, as a function of the values read so far -/
  next : List ℝ → α
  /-- output, as a function of all values read -/
  out : List ℝ → ℝ

namespace AdaptiveQuery

variable {α : Type*}

/-- The values read in the first `k` queries on input `c`. -/
def values (A : AdaptiveQuery α) (c : α → ℝ) : ℕ → List ℝ
  | 0 => []
  | k + 1 => A.values c k ++ [c (A.next (A.values c k))]

/-- The points visited on input `c`. -/
noncomputable def points (A : AdaptiveQuery α) (c : α → ℝ) : Finset α := by
  classical exact (Finset.range A.depth).image fun k => A.next (A.values c k)

/-- The output on input `c`. -/
def eval (A : AdaptiveQuery α) (c : α → ℝ) : ℝ := A.out (A.values c A.depth)

lemma mem_points (A : AdaptiveQuery α) (c : α → ℝ) {k : ℕ} (hk : k < A.depth) :
    A.next (A.values c k) ∈ A.points c := by
  classical
  unfold points
  convert Finset.mem_image_of_mem (fun k => A.next (A.values c k)) (Finset.mem_range.mpr hk)

lemma values_congr (A : AdaptiveQuery α) {c c' : α → ℝ} (h : ∀ x ∈ A.points c, c' x = c x) :
    ∀ k ≤ A.depth, A.values c' k = A.values c k
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := values_congr A h k (by omega)
    simp only [values, ih]
    rw [h _ (A.mem_points c (by omega))]

/-- Adaptivity is harmless: if `c'` agrees with `c` at the points visited on input `c`, the run on
`c'` visits the same points, reads the same values and returns the same output. -/
theorem eval_congr (A : AdaptiveQuery α) {c c' : α → ℝ} (h : ∀ x ∈ A.points c, c' x = c x) :
    A.eval c' = A.eval c := by
  unfold eval; rw [A.values_congr h A.depth le_rfl]

end AdaptiveQuery

section Adaptive

variable {α : Type*} [TopologicalSpace α]

/-- Schemes computed by adaptive point queries satisfy the finite-reading hypothesis. -/
theorem finiteReading_of_adaptive (A : ℕ → AdaptiveQuery α) (Y : ℕ → (α →ᵇ ℝ) → ℝ)
    (hY : ∀ n c, Y n c = (A n).eval c) :
    ∀ n (c c' : α →ᵇ ℝ), (∀ x ∈ (A n).points c, c' x = c x) → Y n c' = Y n c := by
  intro n c c' h
  rw [hY, hY]; exact (A n).eval_congr h

/-- **Impossibility for adaptive point-query schemes.** -/
theorem exists_coeff_not_rate_adaptive
    (T : (α →ᵇ ℝ) → ℝ) (Y : ℕ → (α →ᵇ ℝ) → ℝ) (A : ℕ → AdaptiveQuery α)
    (hY : ∀ n c, Y n c = (A n).eval c)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 ≤ γ₂)
    (hbump : ∀ c : α →ᵇ ℝ, ‖c‖ ≤ 1 / 2 → ∀ (U : Finset α) (ε : ℝ), 0 < ε → ε ≤ 1 / 4 →
      ∃ φ : α →ᵇ ℝ, ‖φ‖ ≤ ε ∧ (∀ x ∈ U, φ x = 0) ∧ 2 * γ₁ * ε ≤ T (c + φ) - T (c - φ))
    (hlip : ∀ c c' : α →ᵇ ℝ, ‖c‖ ≤ 1 → ‖c'‖ ≤ 1 → |T c - T c'| ≤ γ₂ * ‖c - c'‖)
    (ψ : ℕ → ℝ) (hψ : ∀ n, 0 < ψ n) (hψ0 : Tendsto ψ atTop (𝓝 0)) :
    ∃ c : α →ᵇ ℝ, ‖c‖ ≤ 1 / 2 ∧ ∀ M : ℝ, ∃ᶠ n in atTop, M * ψ n < |T c - Y n c| :=
  exists_coeff_not_rate T Y (fun n c => (A n).points c) (finiteReading_of_adaptive A Y hY)
    hγ₁ hγ₂ hbump hlip ψ hψ hψ0

end Adaptive

/-! ### Concrete piecewise-linear bumps on `ℝ` -/

section Bumps

open MeasureTheory

/-- Plateau: `1` on `[−3/4, 3/4]`, `0` outside `(−1, 1)`, linear in between. -/
noncomputable def plateau (x : ℝ) : ℝ := min 1 (max 0 (4 * (1 - |x|)))

/-- Notch: `∏_{u∈U} min(1, |x − u|/r)`, vanishing on `U` and equal to `1` at distance `≥ r`. -/
noncomputable def notch (U : Finset ℝ) (r x : ℝ) : ℝ := ∏ u ∈ U, min 1 (|x - u| / r)

/-- The notch radius `r = 1/(4(#U + 1))`. -/
noncomputable def bumpRadius (U : Finset ℝ) : ℝ := 1 / (4 * ((U.card : ℝ) + 1))

/-- The bump profile `ε · plateau · notch`. -/
noncomputable def bumpFun (U : Finset ℝ) (ε x : ℝ) : ℝ := ε * (plateau x * notch U (bumpRadius U) x)

lemma bumpRadius_pos (U : Finset ℝ) : 0 < bumpRadius U := by unfold bumpRadius; positivity

lemma plateau_nonneg (x : ℝ) : 0 ≤ plateau x :=
  le_min zero_le_one (le_max_left _ _)

lemma plateau_le_one (x : ℝ) : plateau x ≤ 1 := min_le_left _ _

lemma plateau_eq_zero {x : ℝ} (hx : 1 ≤ |x|) : plateau x = 0 := by
  unfold plateau
  rw [max_eq_left (by linarith)]
  exact min_eq_right zero_le_one

lemma plateau_eq_one {x : ℝ} (hx : |x| ≤ 3 / 4) : plateau x = 1 := by
  unfold plateau
  rw [max_eq_right (by linarith)]
  exact min_eq_left (by linarith)

lemma notch_nonneg (U : Finset ℝ) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : 0 ≤ notch U r x :=
  Finset.prod_nonneg fun u _ => le_min zero_le_one (div_nonneg (abs_nonneg _) hr)

lemma notch_le_one (U : Finset ℝ) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : notch U r x ≤ 1 :=
  Finset.prod_le_one₀ (fun u _ => le_min zero_le_one (div_nonneg (abs_nonneg _) hr))
    fun u _ => min_le_left _ _

lemma notch_eq_zero (U : Finset ℝ) (r : ℝ) {x : ℝ} (hx : x ∈ U) : notch U r x = 0 :=
  Finset.prod_eq_zero hx (by simp)

lemma notch_eq_one (U : Finset ℝ) {r : ℝ} (hr : 0 < r) {x : ℝ} (h : ∀ u ∈ U, r ≤ |x - u|) :
    notch U r x = 1 :=
  Finset.prod_eq_one fun u hu => min_eq_left ((one_le_div hr).mpr (h u hu))

lemma continuous_bumpFun (U : Finset ℝ) (ε : ℝ) : Continuous (bumpFun U ε) := by
  have hp : Continuous plateau :=
    continuous_const.min (continuous_const.max (continuous_const.mul
      (continuous_const.sub continuous_abs)))
  have hn : Continuous (notch U (bumpRadius U)) :=
    continuous_finsetProd _ fun u _ => continuous_const.min
      ((continuous_abs.comp (continuous_id.sub continuous_const)).div_const _)
  exact continuous_const.mul (hp.mul hn)

lemma abs_bumpFun_le (U : Finset ℝ) (ε x : ℝ) : ‖bumpFun U ε x‖ ≤ |ε| := by
  have h0 := plateau_nonneg x
  have h1 := plateau_le_one x
  have h2 := notch_nonneg U (bumpRadius_pos U).le x
  have h3 := notch_le_one U (bumpRadius_pos U).le x
  rw [Real.norm_eq_abs, bumpFun, abs_mul, abs_of_nonneg (mul_nonneg h0 h2)]
  have : plateau x * notch U (bumpRadius U) x ≤ 1 := by nlinarith
  nlinarith [abs_nonneg ε]

/-- The bump `ε · plateau · notch` as a bounded continuous function. -/
noncomputable def bump (U : Finset ℝ) (ε : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (bumpFun U ε) (continuous_bumpFun U ε) |ε|
    (abs_bumpFun_le U ε)

lemma bump_apply (U : Finset ℝ) (ε x : ℝ) : bump U ε x = bumpFun U ε x := rfl

lemma bump_nonneg (U : Finset ℝ) {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) : 0 ≤ bump U ε x := by
  rw [bump_apply, bumpFun]
  exact mul_nonneg hε (mul_nonneg (plateau_nonneg x) (notch_nonneg U (bumpRadius_pos U).le x))

lemma norm_bump_le (U : Finset ℝ) {ε : ℝ} (hε : 0 ≤ ε) : ‖bump U ε‖ ≤ ε := by
  have := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (continuous_bumpFun U ε)
    (abs_nonneg ε) (abs_bumpFun_le U ε)
  exact this.trans_eq (abs_of_nonneg hε)

lemma bump_eq_zero_of_mem (U : Finset ℝ) (ε : ℝ) {x : ℝ} (hx : x ∈ U) : bump U ε x = 0 := by
  rw [bump_apply, bumpFun, notch_eq_zero U _ hx]; ring

lemma bump_eq_zero_of_abs (U : Finset ℝ) (ε : ℝ) {x : ℝ} (hx : 1 ≤ |x|) : bump U ε x = 0 := by
  rw [bump_apply, bumpFun, plateau_eq_zero hx]; ring

/-- Pointwise lower bound by indicators: `ε (1_{[−3/4,3/4]} − ∑_u 1_{(u−r,u+r)}) ≤ bump`. -/
lemma bumpFun_ge_indicator (U : Finset ℝ) {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    ε * ((Set.Icc (-3 / 4 : ℝ) (3 / 4)).indicator 1 x
      - ∑ u ∈ U, (Set.Ioo (u - bumpRadius U) (u + bumpRadius U)).indicator 1 x)
      ≤ bumpFun U ε x := by
  have hb : 0 ≤ bumpFun U ε x := bump_nonneg U hε x
  have hsum : 0 ≤ ∑ u ∈ U, (Set.Ioo (u - bumpRadius U) (u + bumpRadius U)).indicator
      (1 : ℝ → ℝ) x :=
    Finset.sum_nonneg fun u _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases hxA : x ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)
  · rw [Set.indicator_of_mem hxA, Pi.one_apply]
    have hp : plateau x = 1 := plateau_eq_one (abs_le.mpr ⟨by linarith [hxA.1], hxA.2⟩)
    by_cases hall : ∀ u ∈ U, bumpRadius U ≤ |x - u|
    · rw [bumpFun, hp, notch_eq_one U (bumpRadius_pos U) hall]
      nlinarith
    · push Not at hall
      obtain ⟨u, hu, hxu⟩ := hall
      have hmem : x ∈ Set.Ioo (u - bumpRadius U) (u + bumpRadius U) := by
        rw [abs_lt] at hxu; constructor <;> linarith
      have h1 : (1 : ℝ) ≤ ∑ u ∈ U, (Set.Ioo (u - bumpRadius U) (u + bumpRadius U)).indicator
          (1 : ℝ → ℝ) x := by
        have := Finset.single_le_sum (f := fun u => (Set.Ioo (u - bumpRadius U)
          (u + bumpRadius U)).indicator (1 : ℝ → ℝ) x)
          (fun u _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hu
        simpa [Set.indicator_of_mem hmem] using this
      nlinarith
  · rw [Set.indicator_of_notMem hxA]
    nlinarith

/-- The mass of the bump on `[−1, 1]` is at least `ε`. -/
theorem bump_mass_ge (U : Finset ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ε ≤ ∫ x in Set.Icc (-1 : ℝ) 1, bump U ε x := by
  set r := bumpRadius U with hr
  have hfin : volume (Set.Icc (-1 : ℝ) 1) ≠ ⊤ := measure_Icc_lt_top.ne
  have hindA : IntegrableOn ((Set.Icc (-3 / 4 : ℝ) (3 / 4)).indicator (1 : ℝ → ℝ)) (Set.Icc (-1 : ℝ) 1) :=
    (integrableOn_const hfin).indicator measurableSet_Icc
  have hindB : ∀ u, IntegrableOn ((Set.Ioo (u - r) (u + r)).indicator (1 : ℝ → ℝ)) (Set.Icc (-1 : ℝ) 1) :=
    fun u => (integrableOn_const hfin).indicator measurableSet_Ioo
  have hint_low : IntegrableOn (fun x => ε * ((Set.Icc (-3 / 4 : ℝ) (3 / 4)).indicator (1 : ℝ → ℝ) x - ∑ u ∈ U, (Set.Ioo (u - r) (u + r)).indicator (1 : ℝ → ℝ) x))
      (Set.Icc (-1 : ℝ) 1) :=
    (hindA.sub (integrable_finsetSum _ fun u _ => hindB u)).const_mul ε
  have hint_bump : IntegrableOn (fun x => bump U ε x) (Set.Icc (-1 : ℝ) 1) :=
    (bump U ε).continuous.integrableOn_Icc
  have hmono := setIntegral_mono hint_low hint_bump (fun x => bumpFun_ge_indicator U hε x)
  have hA : ∫ x in Set.Icc (-1 : ℝ) 1, (Set.Icc (-3 / 4 : ℝ) (3 / 4)).indicator (1 : ℝ → ℝ) x = 3 / 2 := by
    rw [integral_indicator_one measurableSet_Icc, measureReal_restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc (by norm_num) (by norm_num)),
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hB : ∀ u, ∫ x in Set.Icc (-1 : ℝ) 1, (Set.Ioo (u - r) (u + r)).indicator (1 : ℝ → ℝ) x ≤ 2 * r := by
    intro u
    rw [integral_indicator_one measurableSet_Ioo, measureReal_restrict_apply measurableSet_Ioo]
    calc volume.real (Set.Ioo (u - r) (u + r) ∩ Set.Icc (-1) 1) ≤ volume.real (Set.Ioo (u - r) (u + r)) :=
          measureReal_mono Set.inter_subset_left measure_Ioo_lt_top.ne
      _ = 2 * r := by
          rw [Real.volume_real_Ioo_of_le (by linarith [bumpRadius_pos U])]; ring
  have hcalc : ∫ x in Set.Icc (-1 : ℝ) 1, ε * ((Set.Icc (-3 / 4 : ℝ) (3 / 4)).indicator (1 : ℝ → ℝ) x - ∑ u ∈ U, (Set.Ioo (u - r) (u + r)).indicator (1 : ℝ → ℝ) x)
      = ε * (3 / 2 - ∑ u ∈ U, ∫ x in Set.Icc (-1 : ℝ) 1, (Set.Ioo (u - r) (u + r)).indicator (1 : ℝ → ℝ) x) := by
    rw [integral_const_mul, integral_sub hindA (integrable_finsetSum _ fun u _ => hindB u),
      integral_finsetSum _ fun u _ => hindB u, hA]
  have hsumB : ∑ u ∈ U, ∫ x in Set.Icc (-1 : ℝ) 1, (Set.Ioo (u - r) (u + r)).indicator (1 : ℝ → ℝ) x ≤ 1 / 2 := by
    calc ∑ u ∈ U, ∫ x in Set.Icc (-1 : ℝ) 1, (Set.Ioo (u - r) (u + r)).indicator (1 : ℝ → ℝ) x ≤ ∑ u ∈ U, 2 * r :=
          Finset.sum_le_sum fun u _ => hB u
      _ = (U.card : ℝ) * (2 * r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 / 2 := by
          rw [hr, bumpRadius]
          have hc : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
          rw [show (U.card : ℝ) * (2 * (1 / (4 * ((U.card : ℝ) + 1))))
            = (U.card : ℝ) / (2 * ((U.card : ℝ) + 1)) by field_simp; ring]
          rw [div_le_iff₀ (by positivity)]
          linarith
  have : ε ≤ ε * (3 / 2 - ∑ u ∈ U, ∫ x in Set.Icc (-1 : ℝ) 1, (Set.Ioo (u - r) (u + r)).indicator (1 : ℝ → ℝ) x) := by
    nlinarith
  calc ε ≤ _ := this
    _ = _ := hcalc.symm
    _ ≤ _ := hmono

/-- **Bumps.** For every finite `U ⊂ ℝ` and `ε ≥ 0` there is a piecewise-linear-type bump
`φ ∈ ℝ →ᵇ ℝ` with `0 ≤ φ`, `‖φ‖ ≤ ε`, `φ = 0` on `U` and outside `(−1, 1)`, and
`∫_{[−1,1]} φ ≥ ε`. -/
theorem exists_bump (U : Finset ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ φ : ℝ →ᵇ ℝ, (∀ x, 0 ≤ φ x) ∧ ‖φ‖ ≤ ε ∧ (∀ x ∈ U, φ x = 0) ∧
      (∀ x, 1 ≤ |x| → φ x = 0) ∧ ε ≤ ∫ x in Set.Icc (-1 : ℝ) 1, φ x :=
  ⟨bump U ε, bump_nonneg U hε, norm_bump_le U hε, fun _ hx => bump_eq_zero_of_mem U ε hx,
    fun _ hx => bump_eq_zero_of_abs U ε hx, bump_mass_ge U hε⟩

end Bumps

section Concrete

/-- **Impossibility on `ℝ →ᵇ ℝ` with the Duhamel/heat-kernel input.** The bump hypothesis is
replaced by the analytic inequality `T(c+φ) − T(c−φ) ≥ 2γ₁ ∫_{[−1,1]} φ` for nonnegative `φ`
supported in `[−1,1]` with `‖φ‖ ≤ 1/4`. -/
theorem exists_coeff_not_rate_real
    (T : (ℝ →ᵇ ℝ) → ℝ) (Y : ℕ → (ℝ →ᵇ ℝ) → ℝ) (Q : ℕ → (ℝ →ᵇ ℝ) → Finset ℝ)
    (hQ : ∀ n c c', (∀ x ∈ Q n c, c' x = c x) → Y n c' = Y n c)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 ≤ γ₂)
    (hheat : ∀ c : ℝ →ᵇ ℝ, ‖c‖ ≤ 1 / 2 → ∀ φ : ℝ →ᵇ ℝ, (∀ x, 0 ≤ φ x) →
      (∀ x, 1 ≤ |x| → φ x = 0) → ‖φ‖ ≤ 1 / 4 →
      2 * γ₁ * ∫ x in Set.Icc (-1 : ℝ) 1, φ x ≤ T (c + φ) - T (c - φ))
    (hlip : ∀ c c' : ℝ →ᵇ ℝ, ‖c‖ ≤ 1 → ‖c'‖ ≤ 1 → |T c - T c'| ≤ γ₂ * ‖c - c'‖)
    (ψ : ℕ → ℝ) (hψ : ∀ n, 0 < ψ n) (hψ0 : Tendsto ψ atTop (𝓝 0)) :
    ∃ c : ℝ →ᵇ ℝ, ‖c‖ ≤ 1 / 2 ∧ ∀ M : ℝ, ∃ᶠ n in atTop, M * ψ n < |T c - Y n c| := by
  refine exists_coeff_not_rate T Y Q hQ hγ₁ hγ₂ ?_ hlip ψ hψ hψ0
  intro c hc U ε hε hε'
  obtain ⟨φ, h0, hn, hU, hsupp, hmass⟩ := exists_bump U hε.le
  refine ⟨φ, hn, hU, ?_⟩
  have := hheat c hc φ h0 hsupp (hn.trans hε')
  have h2 : 2 * γ₁ * ε ≤ 2 * γ₁ * ∫ x in Set.Icc (-1 : ℝ) 1, φ x := by gcongr
  linarith

/-- `γ₁(t) = √t e^{−t−1/(2t)} / (8√π)`: the Duhamel/heat-kernel separation constant for
`L_c = ∂² + c`, `‖c‖ ≤ 1` (analytic derivation not formalized). -/
noncomputable def heatGammaOne (t : ℝ) : ℝ :=
  Real.sqrt t * Real.exp (-t - 1 / (2 * t)) / (8 * Real.sqrt Real.pi)

/-- `γ₂(t) = (3/2) t e^t`: the Lipschitz constant of `c ↦ (e^{tL_c}1)(0)` on the unit ball
(analytic derivation not formalized). -/
noncomputable def heatGammaTwo (t : ℝ) : ℝ := 3 / 2 * t * Real.exp t

lemma heatGammaOne_pos {t : ℝ} (ht : 0 < t) : 0 < heatGammaOne t := by
  unfold heatGammaOne
  have := Real.sqrt_pos.mpr ht
  have := Real.sqrt_pos.mpr Real.pi_pos
  positivity

lemma heatGammaTwo_pos {t : ℝ} (ht : 0 < t) : 0 < heatGammaTwo t := by
  unfold heatGammaTwo; positivity

/-- **Impossibility with the explicit constants** `γ₁ = √t e^{−t−1/(2t)}/(8√π)`,
`γ₂ = (3/2) t e^t`. Here `T c` stands for `(e^{tL_c}1)(0)`; the two analytic inequalities are
hypotheses. -/
theorem exists_coeff_not_rate_heat {t : ℝ} (ht : 0 < t)
    (T : (ℝ →ᵇ ℝ) → ℝ) (Y : ℕ → (ℝ →ᵇ ℝ) → ℝ) (Q : ℕ → (ℝ →ᵇ ℝ) → Finset ℝ)
    (hQ : ∀ n c c', (∀ x ∈ Q n c, c' x = c x) → Y n c' = Y n c)
    (hheat : ∀ c : ℝ →ᵇ ℝ, ‖c‖ ≤ 1 / 2 → ∀ φ : ℝ →ᵇ ℝ, (∀ x, 0 ≤ φ x) →
      (∀ x, 1 ≤ |x| → φ x = 0) → ‖φ‖ ≤ 1 / 4 →
      2 * heatGammaOne t * ∫ x in Set.Icc (-1 : ℝ) 1, φ x ≤ T (c + φ) - T (c - φ))
    (hlip : ∀ c c' : ℝ →ᵇ ℝ, ‖c‖ ≤ 1 → ‖c'‖ ≤ 1 → |T c - T c'| ≤ heatGammaTwo t * ‖c - c'‖)
    (ψ : ℕ → ℝ) (hψ : ∀ n, 0 < ψ n) (hψ0 : Tendsto ψ atTop (𝓝 0)) :
    ∃ c : ℝ →ᵇ ℝ, ‖c‖ ≤ 1 / 2 ∧ (∀ M : ℝ, ∃ᶠ n in atTop, M * ψ n < |T c - Y n c|) ∧
      ¬ (fun n => T c - Y n c) =O[atTop] ψ := by
  obtain ⟨c, hc, hf⟩ := exists_coeff_not_rate_real T Y Q hQ (heatGammaOne_pos ht)
    (heatGammaTwo_pos ht).le hheat hlip ψ hψ hψ0
  refine ⟨c, hc, hf, fun hO => ?_⟩
  obtain ⟨M, hM⟩ := hO.bound
  obtain ⟨n, hn1, hn2⟩ := ((hf M).and_eventually hM).exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hψ n)] at hn2
  linarith

end Concrete

/-! ## Part C. Conditional geometric convergence -/

section Richardson

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `(τ/j)^k = τ^k j^{−k}`. -/
lemma div_pow_eq_mul_inv (τ : ℝ) (j k : ℕ) : (τ / j) ^ k = τ ^ k * ((j : ℝ) ^ k)⁻¹ := by
  rw [div_pow, div_eq_mul_inv]

/-- **(C2)** Richardson combination of an expansion with factorially growing remainders:
`‖∑ c_j R_j − u‖ ≤ C (2Γτ)^m`. -/
theorem richardson_combination_error (m : ℕ) (hm : 1 ≤ m) {τ C Γ : ℝ} (hτ : 0 ≤ τ)
    (hC : 0 ≤ C) (hΓ : 0 ≤ Γ) (u : V) (E R Rem : ℕ → V)
    (hR : ∀ j ∈ Finset.Icc 1 m, R j = u + ∑ k ∈ Finset.Icc 1 (m - 1), (τ / j) ^ k • E k + Rem j)
    (hRem : ∀ j ∈ Finset.Icc 1 m, ‖Rem j‖ ≤ C * Γ ^ m * (m.factorial : ℝ) * (τ / j) ^ m) :
    ‖∑ j ∈ Finset.Icc 1 m, rich1Weight m j • R j - u‖ ≤ C * (2 * Γ * τ) ^ m := by
  have hsplit : ∑ j ∈ Finset.Icc 1 m, rich1Weight m j • R j - u
      = ∑ j ∈ Finset.Icc 1 m, rich1Weight m j • Rem j := by
    rw [Finset.sum_congr rfl fun j hj => by rw [hR j hj]]
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_smul,
      sum_rich1Weight hm, one_smul]
    rw [Finset.sum_comm]
    have hz : ∑ k ∈ Finset.Icc 1 (m - 1), ∑ j ∈ Finset.Icc 1 m,
        rich1Weight m j • (τ / j) ^ k • E k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
      simp only [smul_smul, ← Finset.sum_smul]
      have : ∑ j ∈ Finset.Icc 1 m, rich1Weight m j * (τ / j) ^ k = 0 := by
        simp only [div_pow_eq_mul_inv]
        have := sum_rich1Weight_mul_inv_pow (m := m) (k := k) hk1 (by omega)
        calc ∑ j ∈ Finset.Icc 1 m, rich1Weight m j * (τ ^ k * ((j : ℝ) ^ k)⁻¹)
            = τ ^ k * ∑ j ∈ Finset.Icc 1 m, rich1Weight m j * ((j : ℝ) ^ k)⁻¹ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [this, mul_zero]
      rw [this, zero_smul]
    rw [hz]; abel
  rw [hsplit]
  calc ‖∑ j ∈ Finset.Icc 1 m, rich1Weight m j • Rem j‖
      ≤ ∑ j ∈ Finset.Icc 1 m, ‖rich1Weight m j • Rem j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 m, |rich1Weight m j| * ((j : ℝ) ^ m)⁻¹
          * (C * Γ ^ m * (m.factorial : ℝ) * τ ^ m) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [norm_smul, Real.norm_eq_abs]
        calc |rich1Weight m j| * ‖Rem j‖
            ≤ |rich1Weight m j| * (C * Γ ^ m * (m.factorial : ℝ) * (τ / j) ^ m) := by
              gcongr; exact hRem j hj
          _ = _ := by rw [div_pow_eq_mul_inv]; ring
    _ = ((2 : ℝ) ^ m - 1) / (m.factorial : ℝ) * (C * Γ ^ m * (m.factorial : ℝ) * τ ^ m) := by
        rw [← Finset.sum_mul, sum_abs_rich1Weight_mul_inv_pow_self]
    _ = C * ((2 : ℝ) ^ m - 1) * (Γ * τ) ^ m := by
        have : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
        field_simp; ring
    _ ≤ C * (2 : ℝ) ^ m * (Γ * τ) ^ m := by
        gcongr; linarith
    _ = C * (2 * Γ * τ) ^ m := by rw [mul_assoc C, ← mul_pow, ← mul_assoc]

/-- **(C3)** Exceptional small nodes: for `j ∈ J₀` the actual `R_j` differs from the formal
expansion `P_j` by at most `B`; then `‖∑ c_j R_j − u‖ ≤ C(2Γτ)^m + B ∑_{J₀}|c_j|`. -/
theorem richardson_combination_error_exceptional (m : ℕ) (hm : 1 ≤ m) {τ C Γ B : ℝ}
    (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hΓ : 0 ≤ Γ) (u : V) (E P R Rem : ℕ → V) (J₀ : Finset ℕ)
    (hJ₀ : J₀ ⊆ Finset.Icc 1 m)
    (hP : ∀ j ∈ Finset.Icc 1 m, P j = u + ∑ k ∈ Finset.Icc 1 (m - 1), (τ / j) ^ k • E k + Rem j)
    (hRem : ∀ j ∈ Finset.Icc 1 m, ‖Rem j‖ ≤ C * Γ ^ m * (m.factorial : ℝ) * (τ / j) ^ m)
    (hgood : ∀ j ∈ Finset.Icc 1 m, j ∉ J₀ → R j = P j)
    (hbad : ∀ j ∈ J₀, ‖R j - P j‖ ≤ B) :
    ‖∑ j ∈ Finset.Icc 1 m, rich1Weight m j • R j - u‖
      ≤ C * (2 * Γ * τ) ^ m + B * ∑ j ∈ J₀, |rich1Weight m j| := by
  have hmain := richardson_combination_error m hm hτ hC hΓ u E P Rem hP hRem
  have hdecomp : ∑ j ∈ Finset.Icc 1 m, rich1Weight m j • R j - u
      = (∑ j ∈ Finset.Icc 1 m, rich1Weight m j • P j - u)
        + ∑ j ∈ J₀, rich1Weight m j • (R j - P j) := by
    have hsub : ∑ j ∈ J₀, rich1Weight m j • (R j - P j)
        = ∑ j ∈ Finset.Icc 1 m, rich1Weight m j • (R j - P j) := by
      refine Finset.sum_subset hJ₀ fun j hj hjJ => ?_
      rw [hgood j hj hjJ, sub_self, smul_zero]
    rw [hsub]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [hdecomp]
  calc ‖(∑ j ∈ Finset.Icc 1 m, rich1Weight m j • P j - u)
        + ∑ j ∈ J₀, rich1Weight m j • (R j - P j)‖
      ≤ ‖∑ j ∈ Finset.Icc 1 m, rich1Weight m j • P j - u‖
        + ‖∑ j ∈ J₀, rich1Weight m j • (R j - P j)‖ := norm_add_le _ _
    _ ≤ C * (2 * Γ * τ) ^ m + ∑ j ∈ J₀, |rich1Weight m j| * B := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact hbad j hj
    _ = C * (2 * Γ * τ) ^ m + B * ∑ j ∈ J₀, |rich1Weight m j| := by
        rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **(C3′)** Variant: `‖R_j − u‖ ≤ B` and `‖P_j − u‖ ≤ B'` on the exceptional set. -/
theorem richardson_combination_error_exceptional' (m : ℕ) (hm : 1 ≤ m) {τ C Γ B B' : ℝ}
    (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hΓ : 0 ≤ Γ) (u : V) (E P R Rem : ℕ → V) (J₀ : Finset ℕ)
    (hJ₀ : J₀ ⊆ Finset.Icc 1 m)
    (hP : ∀ j ∈ Finset.Icc 1 m, P j = u + ∑ k ∈ Finset.Icc 1 (m - 1), (τ / j) ^ k • E k + Rem j)
    (hRem : ∀ j ∈ Finset.Icc 1 m, ‖Rem j‖ ≤ C * Γ ^ m * (m.factorial : ℝ) * (τ / j) ^ m)
    (hgood : ∀ j ∈ Finset.Icc 1 m, j ∉ J₀ → R j = P j)
    (hbadR : ∀ j ∈ J₀, ‖R j - u‖ ≤ B) (hbadP : ∀ j ∈ J₀, ‖P j - u‖ ≤ B') :
    ‖∑ j ∈ Finset.Icc 1 m, rich1Weight m j • R j - u‖
      ≤ C * (2 * Γ * τ) ^ m + (B + B') * ∑ j ∈ J₀, |rich1Weight m j| := by
  refine richardson_combination_error_exceptional m hm hτ hC hΓ u E P R Rem J₀ hJ₀ hP hRem
    hgood fun j hj => ?_
  calc ‖R j - P j‖ = ‖(R j - u) - (P j - u)‖ := by congr 1; abel
    _ ≤ ‖R j - u‖ + ‖P j - u‖ := norm_sub_le _ _
    _ ≤ B + B' := add_le_add (hbadR j hj) (hbadP j hj)

end Richardson

section Stability

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]

/-- **(C1)** A one-step defect `‖S − V‖ ≤ Λτ` with `‖V‖ ≤ e^{ωτ}` gives
`‖S^k‖ ≤ e^{(ω+Λ)kτ}`. -/
theorem norm_pow_le_exp_of_defect {S V : 𝔸} {ω Λ τ : ℝ} (hω : 0 ≤ ω) (hτ : 0 ≤ τ)
    (hV : ‖V‖ ≤ Real.exp (ω * τ)) (hSV : ‖S - V‖ ≤ Λ * τ) (k : ℕ) :
    ‖S ^ k‖ ≤ Real.exp ((ω + Λ) * k * τ) := by
  have hΛτ : 0 ≤ Λ * τ := (norm_nonneg _).trans hSV
  have hS : ‖S‖ ≤ Real.exp ((ω + Λ) * τ) := by
    have h1 : ‖S‖ ≤ ‖V‖ + ‖S - V‖ := by
      calc ‖S‖ = ‖V + (S - V)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have h2 : (1 : ℝ) ≤ Real.exp (ω * τ) := Real.one_le_exp (mul_nonneg hω hτ)
    have h3 : 1 + Λ * τ ≤ Real.exp (Λ * τ) := by linarith [Real.add_one_le_exp (Λ * τ)]
    calc ‖S‖ ≤ Real.exp (ω * τ) + Λ * τ := by linarith
      _ ≤ Real.exp (ω * τ) * (1 + Λ * τ) := by nlinarith
      _ ≤ Real.exp (ω * τ) * Real.exp (Λ * τ) := by gcongr
      _ = Real.exp ((ω + Λ) * τ) := by rw [← Real.exp_add]; ring_nf
  calc ‖S ^ k‖ ≤ ‖S‖ ^ k := norm_pow_le S k
    _ ≤ Real.exp ((ω + Λ) * τ) ^ k := by gcongr
    _ = Real.exp ((ω + Λ) * k * τ) := by rw [← Real.exp_nat_mul]; ring_nf

/-- Powers of a semigroup: `U(τ)^j = U(jτ)`. -/
lemma semigroup_pow_eq (U : ℝ → 𝔸) (hU0 : U 0 = 1)
    (hUadd : ∀ s s', 0 ≤ s → 0 ≤ s' → U (s + s') = U s * U s') {τ : ℝ} (hτ : 0 ≤ τ) (j : ℕ) :
    U τ ^ j = U (j * τ) := by
  induction j with
  | zero => simp [hU0]
  | succ j ih =>
    rw [pow_succ, ih, ← hUadd _ _ (by positivity) hτ]
    congr 1; push_cast; ring

/-- **(C1)** for a semigroup family `U` with `‖U(s)‖ ≤ e^{ωs}`. -/
theorem chernoff_power_bound (U S : ℝ → 𝔸) {ω Λ : ℝ} (hω : 0 ≤ ω)
    (hUbd : ∀ s, 0 ≤ s → ‖U s‖ ≤ Real.exp (ω * s)) {τ : ℝ} (hτ : 0 ≤ τ)
    (hS : ‖S τ - U τ‖ ≤ Λ * τ) (k : ℕ) :
    ‖S τ ^ k‖ ≤ Real.exp ((ω + Λ) * k * τ) :=
  norm_pow_le_exp_of_defect hω hτ (hUbd τ hτ) hS k

/-- Telescoping with exponential bounds:
`‖aⁿ − bⁿ‖ ≤ n e^{κ n} ‖a − b‖` if `‖a‖ ≤ e^κ`, `‖b^j‖ ≤ e^{κ j}`, `κ ≥ 0`. -/
theorem norm_pow_sub_pow_le_exp {a b : 𝔸} {κ : ℝ} (hκ : 0 ≤ κ) (ha : ‖a‖ ≤ Real.exp κ)
    (hb : ∀ j : ℕ, ‖b ^ j‖ ≤ Real.exp (κ * j)) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * Real.exp (κ * n) * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by
      rw [pow_succ', pow_succ']; noncomm_ring
    have hmono : Real.exp (κ * n) ≤ Real.exp (κ * (n + 1 : ℕ)) := by
      gcongr; linarith
    have hexp : Real.exp κ * Real.exp (κ * n) = Real.exp (κ * (n + 1 : ℕ)) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    rw [hid]
    calc ‖a * (a ^ n - b ^ n) + (a - b) * b ^ n‖
        ≤ ‖a‖ * ‖a ^ n - b ^ n‖ + ‖a - b‖ * ‖b ^ n‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ Real.exp κ * (n * Real.exp (κ * n) * ‖a - b‖) + ‖a - b‖ * Real.exp (κ * n) := by
          gcongr; exact hb n
      _ = n * (Real.exp κ * Real.exp (κ * n)) * ‖a - b‖ + Real.exp (κ * n) * ‖a - b‖ := by ring
      _ ≤ n * Real.exp (κ * (n + 1 : ℕ)) * ‖a - b‖ + Real.exp (κ * (n + 1 : ℕ)) * ‖a - b‖ := by
          rw [hexp]; gcongr
      _ = ((n + 1 : ℕ) : ℝ) * Real.exp (κ * (n + 1 : ℕ)) * ‖a - b‖ := by push_cast; ring

/-- **(C4)** Telescoping for Chernoff products:
`‖S(t/n)ⁿ − U(t)‖ ≤ n e^{(ω+Λ)t} ‖S(t/n) − U(t/n)‖`. -/
theorem chernoff_telescoping (U S : ℝ → 𝔸) {ω Λ : ℝ} (hω : 0 ≤ ω) (hΛ : 0 ≤ Λ)
    (hU0 : U 0 = 1) (hUadd : ∀ s s', 0 ≤ s → 0 ≤ s' → U (s + s') = U s * U s')
    (hUbd : ∀ s, 0 ≤ s → ‖U s‖ ≤ Real.exp (ω * s)) {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n)
    (hS : ‖S (t / n) - U (t / n)‖ ≤ Λ * (t / n)) :
    ‖S (t / n) ^ n - U t‖ ≤ n * Real.exp ((ω + Λ) * t) * ‖S (t / n) - U (t / n)‖ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set τ := t / n with hτdef
  have hτ : 0 ≤ τ := div_nonneg ht hnR.le
  have hnτ : (n : ℝ) * τ = t := by rw [hτdef]; field_simp
  have hUt : U t = U τ ^ n := by rw [semigroup_pow_eq U hU0 hUadd hτ, hnτ]
  have hκ : 0 ≤ (ω + Λ) * τ := by positivity
  have hb : ∀ j : ℕ, ‖U τ ^ j‖ ≤ Real.exp ((ω + Λ) * τ * j) := by
    intro j
    rw [semigroup_pow_eq U hU0 hUadd hτ]
    refine (hUbd _ (by positivity)).trans (Real.exp_le_exp.mpr ?_)
    have : 0 ≤ Λ * ((j : ℝ) * τ) := by positivity
    have h2 : ω * ((j : ℝ) * τ) + Λ * ((j : ℝ) * τ) = (ω + Λ) * τ * j := by ring
    linarith
  have ha : ‖S τ‖ ≤ Real.exp ((ω + Λ) * τ) := by
    simpa using norm_pow_le_exp_of_defect hω hτ (hUbd τ hτ) hS 1
  have := norm_pow_sub_pow_le_exp hκ ha hb n
  rw [hUt]
  calc ‖S τ ^ n - U τ ^ n‖ ≤ n * Real.exp ((ω + Λ) * τ * n) * ‖S τ - U τ‖ := this
    _ = n * Real.exp ((ω + Λ) * t) * ‖S τ - U τ‖ := by
        rw [← hnτ]; ring_nf

/-- **(C5)** A one-step defect bound `ε_n` gives the total error `n e^{(ω+Λ)t} ε_n`. -/
theorem chernoff_rate_of_defect (U S : ℝ → 𝔸) {ω Λ : ℝ} (hω : 0 ≤ ω) (hΛ : 0 ≤ Λ)
    (hU0 : U 0 = 1) (hUadd : ∀ s s', 0 ≤ s → 0 ≤ s' → U (s + s') = U s * U s')
    (hUbd : ∀ s, 0 ≤ s → ‖U s‖ ≤ Real.exp (ω * s)) {t : ℝ} (ht : 0 ≤ t) (ε : ℕ → ℝ)
    (hε : ∀ n : ℕ, 0 < n → ‖S (t / n) - U (t / n)‖ ≤ ε n)
    (hεΛ : ∀ n : ℕ, 0 < n → ε n ≤ Λ * (t / n)) {n : ℕ} (hn : 0 < n) :
    ‖S (t / n) ^ n - U t‖ ≤ n * Real.exp ((ω + Λ) * t) * ε n := by
  refine (chernoff_telescoping U S hω hΛ hU0 hUadd hUbd ht hn
    ((hε n hn).trans (hεΛ n hn))).trans ?_
  gcongr
  exact hε n hn

/-- **(C5)** Geometric rate: a one-step defect `‖S(τ) − U(τ)‖ ≤ τ q^{−1/τ}` (`q ≥ 1`) for
`0 < τ ≤ τ₀` gives `‖S(t/n)ⁿ − U(t)‖ ≤ t e^{(ω+1)t} q^{−n/t}` whenever `t/n ≤ τ₀`. -/
theorem chernoff_geometric_rate (U S : ℝ → 𝔸) {ω : ℝ} (hω : 0 ≤ ω)
    (hU0 : U 0 = 1) (hUadd : ∀ s s', 0 ≤ s → 0 ≤ s' → U (s + s') = U s * U s')
    (hUbd : ∀ s, 0 ≤ s → ‖U s‖ ≤ Real.exp (ω * s)) {q τ₀ : ℝ} (hq : 1 ≤ q)
    (hdef : ∀ τ, 0 < τ → τ ≤ τ₀ → ‖S τ - U τ‖ ≤ τ * q ^ (-(1 / τ)))
    {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) (htn : t / n ≤ τ₀) :
    ‖S (t / n) ^ n - U t‖ ≤ t * Real.exp ((ω + 1) * t) * q ^ (-((n : ℝ) / t)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ : 0 < t / n := div_pos ht hnR
  have hd := hdef (t / n) hτ htn
  have hinv : 1 / (t / n) = (n : ℝ) / t := by field_simp
  rw [hinv] at hd
  have hqle : q ^ (-((n : ℝ) / t)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hq (by have := div_pos hnR ht; linarith)
  have hqnn : 0 ≤ q ^ (-((n : ℝ) / t)) := Real.rpow_nonneg (by linarith) _
  have hΛ : ‖S (t / n) - U (t / n)‖ ≤ 1 * (t / n) := by
    refine hd.trans ?_
    rw [one_mul]
    exact mul_le_of_le_one_right hτ.le hqle
  refine (chernoff_telescoping U S hω zero_le_one hU0 hUadd hUbd ht.le hn hΛ).trans ?_
  calc (n : ℝ) * Real.exp ((ω + 1) * t) * ‖S (t / n) - U (t / n)‖
      ≤ n * Real.exp ((ω + 1) * t) * (t / n * q ^ (-((n : ℝ) / t))) := by gcongr
    _ = t * Real.exp ((ω + 1) * t) * q ^ (-((n : ℝ) / t)) := by field_simp

/-- **(C5)** with a depth rule: if `‖S(τ) − U(τ)‖ ≤ C(2Γτ)^{m(τ)}` (e.g. from (C2)) and the depth
`m(τ)` is chosen so that `C(2Γτ)^{m(τ)} ≤ τ q^{−1/τ}`, the Chernoff products converge
geometrically in the number of factors. -/
theorem chernoff_geometric_rate_of_depth (U S : ℝ → 𝔸) {ω : ℝ} (hω : 0 ≤ ω)
    (hU0 : U 0 = 1) (hUadd : ∀ s s', 0 ≤ s → 0 ≤ s' → U (s + s') = U s * U s')
    (hUbd : ∀ s, 0 ≤ s → ‖U s‖ ≤ Real.exp (ω * s)) {q τ₀ C Γ : ℝ} (hq : 1 ≤ q)
    (m : ℝ → ℕ) (hS : ∀ τ, 0 < τ → τ ≤ τ₀ → ‖S τ - U τ‖ ≤ C * (2 * Γ * τ) ^ m τ)
    (hm : ∀ τ, 0 < τ → τ ≤ τ₀ → C * (2 * Γ * τ) ^ m τ ≤ τ * q ^ (-(1 / τ)))
    {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) (htn : t / n ≤ τ₀) :
    ‖S (t / n) ^ n - U t‖ ≤ t * Real.exp ((ω + 1) * t) * q ^ (-((n : ℝ) / t)) :=
  chernoff_geometric_rate U S hω hU0 hUadd hUbd hq
    (fun τ hτ hτ₀ => (hS τ hτ hτ₀).trans (hm τ hτ hτ₀)) ht hn htn

end Stability

end RemizovProblem30Core
