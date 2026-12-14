import Mathlib
import ChernoffProductNotes.RemizovProblem30Core

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false
set_option linter.unusedVariables false

/-!
# Remizov's Problem 30: the abstract layer of the positive theorem

The positive theorem (Richardson-extrapolated frozen-coefficient Gaussian steps
`S(τ) = ∑_{j=1}^{m(τ)} c_j R_ε(τ/j)^j`, `m(τ) = ⌊(κ/τ)^{1/3}⌋`, converging at the rate
`exp(−c n^{1/3})` in `UC_b(ℝ)` for `a = a₀ + ε cos x`) splits into PDE inputs (Dyson branch
estimates) and a purely analytic/abstract layer.  This file formalizes the latter; the PDE
inputs enter as explicit hypotheses.  The weights `c_j = rich1Weight m j` and the stability /
telescoping lemmas come from `RemizovProblem30Core`.

## 1. Weights as Lagrange products
* `rich1Weight_eq_prod`: `c_j = ∏_{i≠j} j/(j−i)` (Lagrange weight at `0` for the nodes `1/i`).

## 2. Hermite–Richardson contour identity and bound (Lemma 1.4)
* `inv_nodal_eq_sum`: partial fractions `1/∏(z − x_i) = ∑ w_i/(z − x_i)` (from `∑ ℓ_i = 1`).
* `kernel_partial_fraction`: `1/(z∏_{j=1}^m(1 − jz)) = 1/z − ∑_j c_j/(z − 1/j)`.
* `hermite_richardson_identity`: for `F` holomorphic on `|u| ≤ r`, `r > 1`,
  `∑ c_j F(1/j) − F(0) = −(2πi)⁻¹ ∮_{|u|=r} F(u)/(u∏_j(1 − ju)) du`
  (Cauchy integral formula, `DifferentiableOn.circleIntegral_sub_inv_smul`).
* `kernel_norm_ge_prod`, `kernel_lower_bound`: `|∏_j(1 − ju)| ≥ ∏_j(jr − 1) ≥ m! r^m/2^m`
  on `|u| = r ≥ 2`.
* `hermite_richardson_bound_prod`: `|∑ c_j F(1/j) − F(0)| ≤ M/∏_j(jr − 1)` (`r > 1`);
  `hermite_richardson_bound`: `≤ 2^m M/(m! r^m)` (`r ≥ 2`), where `|F| ≤ M` on `|u| = r`.
* `prod_two_sub_inv_sq_mul_ge`, `prod_two_sub_inv_ge`: `∏_{j=1}^m (2 − 1/j) ≥ 2^m/(2√m)`;
  `hermite_richardson_bound_circle_two`: at `r = 2`,
  `|∑ c_j F(1/j) − F(0)| ≤ 2√m 2^{−m} M/m!` (`m ≥ 1`).

## 3. Carlson-type `L¹` bound
* `integral_abs_le_weighted`: if `h, xh ∈ L²(ℝ)` then `h ∈ L¹` and
  `∫|h| ≤ πR/(2λ) + (λ/2)(‖h‖₂² + ‖xh‖₂²/R²)` for all `R, λ > 0`
  (pointwise AM–GM with the weight `1 + (x/R)²`, `∫(1 + (x/R)²)⁻¹ = πR`).
* `carlson_L1_sq`: `(∫|h|)² ≤ 2π ‖h‖₂ ‖xh‖₂`.
* `carlson_of_plancherel`: with the Plancherel identities `‖ǧ‖₂² = ‖g‖₂²/2π`,
  `‖xǧ‖₂² = ‖g′‖₂²/2π` as hypotheses, `‖ǧ‖₁ ≤ (‖g‖₂‖g′‖₂)^{1/2}` (constant `1 ≤ 2/√π`).
  Plancherel itself is not re-derived here.

## 4–5. Abstract assembly
* `richardson_dyson_hasSum`: Dyson expansions `R_j = ∑ ε^N T_{N,j}`, `U = ∑ ε^N T_N` with a
  common zeroth term give `∑ c_j R_j − U = ∑_{N≥1} ε^N 𝔇_N`, `𝔇_N = ∑_j c_j T_{N,j} − T_N`.
* `one_step_assembly`: tail bounds `‖𝔇_N‖ ≤ C₀Λ^m Q^N` (`N > m`, `|ε|Q ≤ θ`, `Λθ ≤ 1/2`) and
  low/high split bounds `‖𝔇_N‖ ≤ (C₁ m^p (N!/m!) B^N + C₂H^N) 2^{−m}` (`N ≤ m`, `|ε|B ≤ 1`,
  `|ε|H ≤ 1/2`) give `‖∑ ε^N 𝔇_N‖ ≤ (C₀θ/(1−θ) + eC₁ + 2C₂) m^p 2^{−m}`.
* `depth κ τ = ⌊(κ/τ)^{1/3}⌋`; `rate_of_defect`: for a contraction semigroup `U` and a defect
  `‖S(τ) − U(τ)‖ ≤ C m(τ)^p 2^{−m(τ)}` on `(0, κ]`,
  `‖S(t/n)ⁿ − U(t)‖ ≤ 2C e^{CKt/κ} · n · x^p · 2^{−x}`, `x = (κn/t)^{1/3}`, `K = K(p)`.
  For `p = 3/4` this is `C(t) n^{5/4} 2^{−(κn/t)^{1/3}}`.
* `rate_of_branch_bounds`: the composition (branch bounds at every `τ ≤ κ` ⇒ the rate).
-/

namespace RemizovProblem30Positive

open Filter Topology Set Finset Complex MeasureTheory
open RemizovProblem30Core

/-! ## 1. The order-one weights as Lagrange products -/

section WeightProduct

/-- `c_j = ∏_{i ≠ j} j/(j − i)`, the Lagrange weight at `0` for the nodes `1/i`. -/
theorem rich1Weight_eq_prod {m j : ℕ} (hj : j ∈ Finset.Icc 1 m) :
    rich1Weight m j = ∏ i ∈ (Finset.Icc 1 m).erase j, ((j : ℝ) / ((j : ℝ) - i)) := by
  obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_erase_of_mem hj, Nat.card_Icc,
    ChernoffProductNotes.ChernoffSuperfastTangency.prod_Icc_erase_sub j hj1 m hjm, rich1Weight]
  have h1 : ((m - j).factorial : ℝ) ≠ 0 := by exact_mod_cast (m - j).factorial_ne_zero
  have h2 : ((j - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (j - 1).factorial_ne_zero
  have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hfl : (j.factorial : ℝ) = j * ((j - 1).factorial : ℝ) := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp [Nat.factorial_succ]
  have hpow : (j : ℝ) ^ m = (j : ℝ) ^ (m + 1 - 1 - 1) * j := by
    rw [← pow_succ]; congr 1; omega
  have hsq : (-1 : ℝ) ^ ((m - j) * 2) = 1 := by
    rw [mul_comm, pow_mul]; norm_num
  rw [hfl, hpow]
  field_simp
  rw [← pow_mul, hsq]

theorem rich1Weight_eq_prod_complex {m j : ℕ} (hj : j ∈ Finset.Icc 1 m) :
    (rich1Weight m j : ℂ) = ∏ i ∈ (Finset.Icc 1 m).erase j, ((j : ℂ) / ((j : ℂ) - i)) := by
  rw [rich1Weight_eq_prod hj]; push_cast; rfl

end WeightProduct

/-! ## 2. The Hermite–Richardson contour identity and bound -/

section Hermite

/-- The interpolation nodes `0, 1, 1/2, …` (`node 0 = 0⁻¹ = 0`). -/
noncomputable def node (i : ℕ) : ℂ := (i : ℂ)⁻¹

@[simp] lemma node_apply (i : ℕ) : node i = (i : ℂ)⁻¹ := rfl

lemma node_injective : Function.Injective node := by
  intro i k h
  simp only [node_apply, inv_inj, Nat.cast_inj] at h
  exact h

/-- Partial fractions for the inverse nodal polynomial (from `∑ ℓ_i = 1`):
`(∏_{i∈s} (z − x_i))⁻¹ = ∑_{i∈s} w_i (z − x_i)⁻¹`, `w_i = ∏_{k≠i} (x_i − x_k)⁻¹`. -/
theorem inv_nodal_eq_sum (s : Finset ℕ) (hs : s.Nonempty) {z : ℂ} (hz : ∀ i ∈ s, z ≠ node i) :
    (∏ i ∈ s, (z - node i))⁻¹ = ∑ i ∈ s, Lagrange.nodalWeight s node i * (z - node i)⁻¹ := by
  have h1 := Lagrange.sum_basis (s := s) (v := node) (node_injective.injOn) hs
  have h2 := congrArg (Polynomial.eval z) h1
  rw [Polynomial.eval_finsetSum, Polynomial.eval_one,
    Finset.sum_congr rfl (fun i hi => Lagrange.eval_basis_not_at_node hi (hz i hi)),
    ← Finset.mul_sum, Lagrange.eval_nodal] at h2
  exact (eq_inv_of_mul_eq_one_right h2).symm

/-- Partial fractions of the Hermite–Richardson kernel:
`1/(z ∏_{j=1}^m (1 − jz)) = 1/z − ∑_j c_j/(z − 1/j)`. -/
theorem kernel_partial_fraction (m : ℕ) {z : ℂ} (hz0 : z ≠ 0)
    (hzj : ∀ j ∈ Finset.Icc 1 m, z ≠ (j : ℂ)⁻¹) :
    (z * ∏ j ∈ Finset.Icc 1 m, (1 - (j : ℂ) * z))⁻¹
      = z⁻¹ - ∑ j ∈ Finset.Icc 1 m, (rich1Weight m j : ℂ) * (z - (j : ℂ)⁻¹)⁻¹ := by
  classical
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 m := by simp
  have hz' : ∀ i ∈ insert 0 (Finset.Icc 1 m), z ≠ node i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa using hz0
    · exact hzj i hi
  have key := inv_nodal_eq_sum (insert 0 (Finset.Icc 1 m)) (Finset.insert_nonempty _ _) hz'
  rw [Finset.prod_insert h0, Finset.sum_insert h0] at key
  simp only [node_apply, Nat.cast_zero, inv_zero, sub_zero] at key
  set K : ℂ := ∏ j ∈ Finset.Icc 1 m, (-(j : ℂ)) with hKdef
  have hjne : ∀ j ∈ Finset.Icc 1 m, (j : ℂ) ≠ 0 := by
    intro j hj
    exact_mod_cast (show j ≠ 0 by have := (Finset.mem_Icc.mp hj).1; omega)
  have hK : K ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj => neg_ne_zero.mpr (hjne j hj)
  have hprod : ∏ j ∈ Finset.Icc 1 m, (1 - (j : ℂ) * z)
      = K * ∏ j ∈ Finset.Icc 1 m, (z - (j : ℂ)⁻¹) := by
    rw [hKdef, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have := hjne j hj
    field_simp
    ring
  have hw0 : Lagrange.nodalWeight (insert 0 (Finset.Icc 1 m)) node 0 = K := by
    rw [Lagrange.nodalWeight, Finset.erase_insert h0, hKdef]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp
  have hwj : ∀ j ∈ Finset.Icc 1 m,
      Lagrange.nodalWeight (insert 0 (Finset.Icc 1 m)) node j = -K * (rich1Weight m j : ℂ) := by
    intro j hj
    have hj0 : (0 : ℕ) ≠ j := by have := (Finset.mem_Icc.mp hj).1; omega
    rw [Lagrange.nodalWeight, Finset.erase_insert_of_ne hj0,
      Finset.prod_insert (by simp : (0 : ℕ) ∉ (Finset.Icc 1 m).erase j),
      rich1Weight_eq_prod_complex hj, hKdef,
      ← Finset.mul_prod_erase (Finset.Icc 1 m) (fun k : ℕ => -(k : ℂ)) hj]
    rw [show -(-(j : ℂ) * ∏ k ∈ (Finset.Icc 1 m).erase j, -(k : ℂ))
        * ∏ k ∈ (Finset.Icc 1 m).erase j, ((j : ℂ) / ((j : ℂ) - k))
        = (j : ℂ) * ∏ k ∈ (Finset.Icc 1 m).erase j, (-(k : ℂ) * ((j : ℂ) / ((j : ℂ) - k))) by
      rw [Finset.prod_mul_distrib]; ring]
    have hjc := hjne j hj
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun k hk => ?_
      obtain ⟨hkj, hk'⟩ := Finset.mem_erase.mp hk
      have hkc := hjne k hk'
      have h1 : (j : ℂ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkj.symm)
      have h2 : (k : ℂ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkj)
      simp only [node_apply]
      have h3 : (j : ℂ)⁻¹ - (k : ℂ)⁻¹ = ((k : ℂ) - j) / (j * k) := by field_simp
      rw [h3, inv_div]
      field_simp
      ring
  have hsum : ∑ j ∈ Finset.Icc 1 m,
      Lagrange.nodalWeight (insert 0 (Finset.Icc 1 m)) node j * (z - (j : ℂ)⁻¹)⁻¹
      = -K * ∑ j ∈ Finset.Icc 1 m, (rich1Weight m j : ℂ) * (z - (j : ℂ)⁻¹)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [hwj j hj]; ring
  rw [hw0, hsum] at key
  rw [hprod, mul_left_comm, mul_inv, key]
  set S := ∑ j ∈ Finset.Icc 1 m, (rich1Weight m j : ℂ) * (z - (j : ℂ)⁻¹)⁻¹
  field_simp
  ring

lemma continuousOn_sub_inv_smul {F : ℂ → ℂ} {r : ℝ} (hF : ContinuousOn F (Metric.closedBall 0 r))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r) :
    ContinuousOn (fun z => (z - w)⁻¹ • F z) (Metric.sphere 0 r) := by
  simp only [smul_eq_mul]
  refine ContinuousOn.mul ?_ (hF.mono Metric.sphere_subset_closedBall)
  refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => sub_ne_zero.mpr ?_
  rintro rfl
  rw [mem_sphere_zero_iff_norm] at hz
  rw [mem_ball_zero_iff] at hw
  linarith

lemma inv_nat_mem_ball {m : ℕ} {r : ℝ} (hr : 1 < r) {j : ℕ} (hj : j ∈ Finset.Icc 1 m) :
    ((j : ℂ)⁻¹) ∈ Metric.ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff, norm_inv, Complex.norm_natCast]
  have : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  have : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
  linarith

/-- **Hermite–Richardson identity** (Lemma 1.4): for `F` holomorphic on the closed disc
`|u| ≤ r`, `r > 1`,
`∑_{j=1}^m c_j F(1/j) − F(0) = −(2πi)⁻¹ ∮_{|u|=r} F(u) / (u ∏_j (1 − ju)) du`. -/
theorem hermite_richardson_identity (m : ℕ) {r : ℝ} (hr : 1 < r) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.closedBall 0 r)) :
    ∑ j ∈ Finset.Icc 1 m, (rich1Weight m j : ℂ) * F ((j : ℂ)⁻¹) - F 0
      = -((2 * Real.pi * I : ℂ)⁻¹ •
          ∮ z in C(0, r), F z / (z * ∏ j ∈ Finset.Icc 1 m, (1 - (j : ℂ) * z))) := by
  have hr0 : 0 < r := by linarith
  have hcont := hF.continuousOn
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr0
  have heq : EqOn (fun z => F z / (z * ∏ j ∈ Finset.Icc 1 m, (1 - (j : ℂ) * z)))
      (fun z => (z - 0)⁻¹ • F z
        - ∑ j ∈ Finset.Icc 1 m, (rich1Weight m j : ℂ) • ((z - (j : ℂ)⁻¹)⁻¹ • F z))
      (Metric.sphere 0 r) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
    have hzj : ∀ j ∈ Finset.Icc 1 m, z ≠ (j : ℂ)⁻¹ := by
      intro j hj rfl
      have := inv_nat_mem_ball hr hj
      rw [mem_ball_zero_iff] at this
      linarith
    simp only [smul_eq_mul, sub_zero]
    rw [div_eq_mul_inv, kernel_partial_fraction m hz0 hzj, mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have hint : ∀ w ∈ Metric.ball (0 : ℂ) r, CircleIntegrable (fun z => (z - w)⁻¹ • F z) 0 r :=
    fun w hw => (continuousOn_sub_inv_smul hcont hw).circleIntegrable hr0.le
  have hintj : ∀ j ∈ Finset.Icc 1 m,
      CircleIntegrable (fun z => (rich1Weight m j : ℂ) • ((z - (j : ℂ)⁻¹)⁻¹ • F z)) 0 r :=
    fun j hj => ((continuousOn_sub_inv_smul hcont (inv_nat_mem_ball hr hj)).const_smul
      (rich1Weight m j : ℂ)).circleIntegrable hr0.le
  rw [circleIntegral.integral_congr hr0.le heq,
    circleIntegral.integral_sub (hint 0 h0) (CircleIntegrable.fun_sum _ hintj),
    circleIntegral.integral_fun_sum hintj, hF.circleIntegral_sub_inv_smul h0]
  simp only [circleIntegral.integral_smul]
  have hcj : ∀ j ∈ Finset.Icc 1 m, (rich1Weight m j : ℂ) • ∮ z in C(0, r), (z - (j : ℂ)⁻¹)⁻¹ • F z
      = (2 * Real.pi * I : ℂ) * ((rich1Weight m j : ℂ) * F ((j : ℂ)⁻¹)) := by
    intro j hj
    rw [hF.circleIntegral_sub_inv_smul (inv_nat_mem_ball hr hj), smul_eq_mul, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hcj, ← Finset.mul_sum, smul_eq_mul, smul_eq_mul, ← mul_sub,
    inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero, I_ne_zero])]
  ring

/-- Lower bound for the kernel: `|∏_{j=1}^m (1 − ju)| ≥ ∏_j (jr − 1)` on `|u| = r ≥ 1`. -/
theorem kernel_norm_ge_prod (m : ℕ) {r : ℝ} (hr : 1 ≤ r) {z : ℂ} (hz : ‖z‖ = r) :
    ∏ j ∈ Finset.Icc 1 m, ((j : ℝ) * r - 1) ≤ ‖∏ j ∈ Finset.Icc 1 m, (1 - (j : ℂ) * z)‖ := by
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun j hj => ?_) (fun j hj => ?_)
  · have : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    nlinarith
  · rw [norm_sub_rev]
    have := norm_sub_norm_le ((j : ℂ) * z) 1
    rw [norm_mul, Complex.norm_natCast, hz, norm_one] at this
    exact this

/-- `∏_{j=1}^m j = m!`. -/
lemma prod_Icc_natCast_eq_factorial (m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, (j : ℝ) = (m.factorial : ℝ) := by
  rw [Icc_one_eq_Ico, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]

/-- `∏_{j=1}^m (jr − 1) ≥ m! r^m / 2^m` for `r ≥ 2`. -/
theorem factorial_mul_pow_div_le_prod (m : ℕ) {r : ℝ} (hr : 2 ≤ r) :
    (m.factorial : ℝ) * r ^ m / 2 ^ m ≤ ∏ j ∈ Finset.Icc 1 m, ((j : ℝ) * r - 1) := by
  have heq : (m.factorial : ℝ) * r ^ m / 2 ^ m = ∏ j ∈ Finset.Icc 1 m, ((j : ℝ) * (r / 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, add_tsub_cancel_right,
      prod_Icc_natCast_eq_factorial, div_pow]
    ring
  rw [heq]
  refine Finset.prod_le_prod₀ (fun j hj => by positivity) (fun j hj => ?_)
  have : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  nlinarith

/-- **Kernel lower bound**: `|∏_{j=1}^m (1 − ju)| ≥ m! r^m / 2^m` for `|u| = r ≥ 2`. -/
theorem kernel_lower_bound (m : ℕ) {r : ℝ} (hr : 2 ≤ r) {z : ℂ} (hz : ‖z‖ = r) :
    (m.factorial : ℝ) * r ^ m / 2 ^ m ≤ ‖∏ j ∈ Finset.Icc 1 m, (1 - (j : ℂ) * z)‖ :=
  (factorial_mul_pow_div_le_prod m hr).trans (kernel_norm_ge_prod m (by linarith) hz)

/-- **Hermite–Richardson bound**, sharp form: for `r > 1` and `|F| ≤ M` on `|u| = r`,
`|∑ c_j F(1/j) − F(0)| ≤ M / ∏_j (jr − 1) = M / (m! ∏_j (r − 1/j))`. -/
theorem hermite_richardson_bound_prod (m : ℕ) {r : ℝ} (hr : 1 < r) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.closedBall 0 r)) {M : ℝ}
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖F z‖ ≤ M) :
    ‖∑ j ∈ Finset.Icc 1 m, (rich1Weight m j : ℂ) * F ((j : ℂ)⁻¹) - F 0‖
      ≤ M / ∏ j ∈ Finset.Icc 1 m, ((j : ℝ) * r - 1) := by
  have hr0 : 0 < r := by linarith
  have hM0 : 0 ≤ M := by
    refine (norm_nonneg _).trans (hM (r : ℂ) ?_)
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  set P := ∏ j ∈ Finset.Icc 1 m, ((j : ℝ) * r - 1) with hPdef
  have hP : 0 < P := Finset.prod_pos fun j hj => by
    have : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    nlinarith
  rw [hermite_richardson_identity m hr hF, norm_neg]
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr0.le
    (C := M / (r * P)) fun z hz => ?_).trans (le_of_eq ?_)
  · rw [mem_sphere_zero_iff_norm] at hz
    rw [norm_div, norm_mul, hz]
    have hk := kernel_norm_ge_prod m hr.le hz
    exact div_le_div₀ hM0 (hM z (by rwa [mem_sphere_zero_iff_norm])) (by positivity)
      (mul_le_mul_of_nonneg_left hk hr0.le)
  · field_simp

/-- **Hermite–Richardson bound** (Lemma 1.4): for `r ≥ 2` and `|F| ≤ M` on `|u| = r`,
`|∑_{j=1}^m c_j F(1/j) − F(0)| ≤ 2^m M / (m! r^m)`. -/
theorem hermite_richardson_bound (m : ℕ) {r : ℝ} (hr : 2 ≤ r) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.closedBall 0 r)) {M : ℝ}
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖F z‖ ≤ M) :
    ‖∑ j ∈ Finset.Icc 1 m, (rich1Weight m j : ℂ) * F ((j : ℂ)⁻¹) - F 0‖
      ≤ 2 ^ m * M / ((m.factorial : ℝ) * r ^ m) := by
  have hr0 : 0 < r := by linarith
  have hM0 : 0 ≤ M := by
    refine (norm_nonneg _).trans (hM (r : ℂ) ?_)
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  refine (hermite_richardson_bound_prod m (by linarith) hF hM).trans ?_
  have hpos : 0 < (m.factorial : ℝ) * r ^ m / 2 ^ m := by
    have := m.factorial_pos; positivity
  calc M / ∏ j ∈ Finset.Icc 1 m, ((j : ℝ) * r - 1)
      ≤ M / ((m.factorial : ℝ) * r ^ m / 2 ^ m) :=
        div_le_div_of_nonneg_left hM0 hpos (factorial_mul_pow_div_le_prod m hr)
    _ = 2 ^ m * M / ((m.factorial : ℝ) * r ^ m) := by
        have := m.factorial_pos
        field_simp

/-- `(∏_{j=1}^m (2 − 1/j))² · m ≥ 4^m/4` for `m ≥ 1` (induction; the step is
`(2m+1)² ≥ 4m(m+1)`). -/
theorem prod_two_sub_inv_sq_mul_ge (m : ℕ) (hm : 1 ≤ m) :
    4 ^ m / 4 ≤ (∏ j ∈ Finset.Icc 1 m, (2 - 1 / (j : ℝ))) ^ 2 * m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    set P := ∏ j ∈ Finset.Icc 1 m, (2 - 1 / (j : ℝ))
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < m := by linarith
    have hfac : (2 - 1 / ((m + 1 : ℕ) : ℝ)) = (2 * m + 1) / (m + 1) := by
      push_cast; field_simp; ring
    rw [hfac]
    push_cast
    have hkey : (4 : ℝ) * m * (m + 1) ≤ (2 * m + 1) ^ 2 := by nlinarith
    have hP2 : 0 ≤ P ^ 2 := sq_nonneg P
    rw [mul_pow, div_pow, pow_succ]
    have hm1 : (0 : ℝ) < m + 1 := by linarith
    rw [show P ^ 2 * ((2 * (m : ℝ) + 1) ^ 2 / (m + 1) ^ 2) * (m + 1)
        = P ^ 2 * (2 * m + 1) ^ 2 / (m + 1) by field_simp]
    rw [le_div_iff₀ hm1]
    calc (4 : ℝ) ^ m * 4 / 4 * (m + 1) = 4 * (4 ^ m / 4) * (m + 1) := by ring
      _ ≤ 4 * (P ^ 2 * m) * (m + 1) := by gcongr
      _ = P ^ 2 * (4 * m * (m + 1)) := by ring
      _ ≤ P ^ 2 * (2 * m + 1) ^ 2 := by gcongr

/-- `∏_{j=1}^m (2 − 1/j) ≥ 2^m/(2√m)` for `m ≥ 1`. -/
theorem prod_two_sub_inv_ge (m : ℕ) (hm : 1 ≤ m) :
    2 ^ m / (2 * Real.sqrt m) ≤ ∏ j ∈ Finset.Icc 1 m, (2 - 1 / (j : ℝ)) := by
  set Q := ∏ j ∈ Finset.Icc 1 m, (2 - 1 / (j : ℝ))
  have hQ : 0 ≤ Q := Finset.prod_nonneg fun j hj => by
    have : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have : 1 / (j : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact this
    linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmR
  have h := prod_two_sub_inv_sq_mul_ge m hm
  have hsq : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt hmR.le
  rw [div_le_iff₀ (by positivity)]
  have h4 : (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h1 : ((2 : ℝ) ^ m) ^ 2 ≤ (Q * (2 * Real.sqrt m)) ^ 2 := by
    have : (Q * (2 * Real.sqrt m)) ^ 2 = 4 * (Q ^ 2 * m) := by rw [mul_pow, mul_pow, hsq]; ring
    rw [this, ← h4]; linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1

/-- `∏_{j=1}^m (2j − 1) = m! ∏_{j=1}^m (2 − 1/j)`. -/
lemma prod_two_mul_sub_one_eq (m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, ((j : ℝ) * 2 - 1)
      = (m.factorial : ℝ) * ∏ j ∈ Finset.Icc 1 m, (2 - 1 / (j : ℝ)) := by
  rw [← prod_Icc_natCast_eq_factorial, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  have : (j : ℝ) ≠ 0 := by
    have : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    positivity
  field_simp

/-- **Hermite–Richardson bound on the circle `|u| = 2`** (Lemma 1.4 at `r = 2`): for `m ≥ 1`,
`F` holomorphic on `|u| ≤ 2` and `|F| ≤ M` on `|u| = 2`,
`|∑_{j=1}^m c_j F(1/j) − F(0)| ≤ 2√m · 2^{−m} · M / m!`. -/
theorem hermite_richardson_bound_circle_two (m : ℕ) (hm : 1 ≤ m) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.closedBall 0 2)) {M : ℝ}
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) 2, ‖F z‖ ≤ M) :
    ‖∑ j ∈ Finset.Icc 1 m, (rich1Weight m j : ℂ) * F ((j : ℂ)⁻¹) - F 0‖
      ≤ 2 * Real.sqrt m * M / (2 ^ m * (m.factorial : ℝ)) := by
  have hM0 : 0 ≤ M := by
    refine (norm_nonneg _).trans (hM (2 : ℂ) ?_)
    rw [mem_sphere_zero_iff_norm]; norm_num
  refine (hermite_richardson_bound_prod m (by norm_num : (1 : ℝ) < 2) hF hM).trans ?_
  rw [prod_two_mul_sub_one_eq]
  have hQ := prod_two_sub_inv_ge m hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmR
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hpos : 0 < 2 ^ m / (2 * Real.sqrt m) := by positivity
  calc M / ((m.factorial : ℝ) * ∏ j ∈ Finset.Icc 1 m, (2 - 1 / (j : ℝ)))
      ≤ M / ((m.factorial : ℝ) * (2 ^ m / (2 * Real.sqrt m))) := by
        gcongr
    _ = 2 * Real.sqrt m * M / (2 ^ m * (m.factorial : ℝ)) := by
        field_simp

end Hermite

/-! ## 3. Carlson-type `L¹` bound (weighted Cauchy–Schwarz split) -/

section Carlson

/-- Pointwise AM–GM with a positive weight `w`: `|a| ≤ (2λw)⁻¹ + (λ/2) w a²`. -/
lemma abs_le_weighted (a w l : ℝ) (hw : 0 < w) (hl : 0 < l) :
    |a| ≤ (2 * l)⁻¹ * w⁻¹ + l / 2 * (w * a ^ 2) := by
  have h : 0 ≤ (l * w * |a| - 1) ^ 2 := sq_nonneg _
  have key : 2 * l * w * |a| ≤ 1 + (l * w * |a|) ^ 2 := by nlinarith [h]
  have heq : (2 * l)⁻¹ * w⁻¹ + l / 2 * (w * a ^ 2) = (1 + (l * w * |a|) ^ 2) / (2 * l * w) := by
    rw [← sq_abs a]; field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  linarith

/-- `∫ (1 + (x/R)²)⁻¹ dx = πR`. -/
lemma integral_inv_one_add_div_sq {R : ℝ} (hR : 0 < R) :
    ∫ x : ℝ, (1 + (x / R) ^ 2)⁻¹ = Real.pi * R := by
  rw [Measure.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹) R, integral_univ_inv_one_add_sq,
    abs_of_pos hR, smul_eq_mul]
  ring

lemma integrable_inv_one_add_div_sq {R : ℝ} (hR : 0 < R) :
    Integrable fun x : ℝ => (1 + (x / R) ^ 2)⁻¹ :=
  (integrable_inv_one_add_sq).comp_div hR.ne'

/-- **Weighted Cauchy–Schwarz split.** If `h, x h ∈ L²(ℝ)`, then `h ∈ L¹` and, for all
`R, λ > 0`, `∫|h| ≤ πR/(2λ) + (λ/2)(‖h‖₂² + ‖x h‖₂²/R²)`. -/
theorem integral_abs_le_weighted {h : ℝ → ℝ} (hm : AEStronglyMeasurable h volume)
    (h2 : Integrable fun x => h x ^ 2) (hx2 : Integrable fun x => (x * h x) ^ 2)
    {R l : ℝ} (hR : 0 < R) (hl : 0 < l) :
    Integrable h ∧ ∫ x, |h x| ≤ Real.pi * R / (2 * l)
      + l / 2 * ((∫ x, h x ^ 2) + (∫ x, (x * h x) ^ 2) / R ^ 2) := by
  set g : ℝ → ℝ := fun x => (2 * l)⁻¹ * (1 + (x / R) ^ 2)⁻¹
    + l / 2 * (h x ^ 2 + (x * h x) ^ 2 / R ^ 2) with hgdef
  have hg : Integrable g :=
    ((integrable_inv_one_add_div_sq hR).const_mul _).add
      ((h2.add (hx2.div_const _)).const_mul _)
  have hpt : ∀ x, |h x| ≤ g x := by
    intro x
    have hw : 0 < 1 + (x / R) ^ 2 := by positivity
    have := abs_le_weighted (h x) (1 + (x / R) ^ 2) l hw hl
    have heq : (1 + (x / R) ^ 2) * h x ^ 2 = h x ^ 2 + (x * h x) ^ 2 / R ^ 2 := by
      field_simp
    rw [heq] at this
    exact this
  have hint : Integrable h := hg.mono' hm (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hpt x)
  refine ⟨hint, ?_⟩
  have hI1 : Integrable fun x : ℝ => (2 * l)⁻¹ * (1 + (x / R) ^ 2)⁻¹ :=
    (integrable_inv_one_add_div_sq hR).const_mul _
  have hx2' : Integrable fun x : ℝ => (x * h x) ^ 2 / R ^ 2 := hx2.div_const _
  have hI2' : Integrable fun x : ℝ => h x ^ 2 + (x * h x) ^ 2 / R ^ 2 := h2.add hx2'
  have hI2 : Integrable fun x : ℝ => l / 2 * (h x ^ 2 + (x * h x) ^ 2 / R ^ 2) :=
    hI2'.const_mul _
  calc ∫ x, |h x| ≤ ∫ x, g x := integral_mono hint.abs hg hpt
    _ = (2 * l)⁻¹ * (Real.pi * R) + l / 2 * ((∫ x, h x ^ 2) + (∫ x, (x * h x) ^ 2) / R ^ 2) := by
        simp only [hgdef]
        rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul,
          integral_inv_one_add_div_sq hR, integral_add h2 hx2', integral_div]
    _ = Real.pi * R / (2 * l) + l / 2 * ((∫ x, h x ^ 2) + (∫ x, (x * h x) ^ 2) / R ^ 2) := by
        field_simp

/-- **Carlson-type inequality** (optimized split): if `h, x h ∈ L²(ℝ)` are nonzero, then
`(∫|h|)² ≤ 2π ‖h‖₂ ‖x h‖₂`. -/
theorem carlson_L1_sq {h : ℝ → ℝ} (hm : AEStronglyMeasurable h volume)
    (h2 : Integrable fun x => h x ^ 2) (hx2 : Integrable fun x => (x * h x) ^ 2)
    (hA : 0 < ∫ x, h x ^ 2) (hB : 0 < ∫ x, (x * h x) ^ 2) :
    (∫ x, |h x|) ^ 2 ≤ 2 * Real.pi * Real.sqrt ((∫ x, h x ^ 2) * ∫ x, (x * h x) ^ 2) := by
  set A := ∫ x, h x ^ 2 with hAdef
  set B := ∫ x, (x * h x) ^ 2 with hBdef
  set R := Real.sqrt (B / A) with hRdef
  have hR : 0 < R := Real.sqrt_pos.mpr (div_pos hB hA)
  set l := Real.sqrt (Real.pi * R / (2 * A)) with hldef
  have hl : 0 < l := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = B / A := Real.sq_sqrt (div_pos hB hA).le
  have hl2 : l ^ 2 = Real.pi * R / (2 * A) := Real.sq_sqrt (by positivity)
  obtain ⟨-, hbd⟩ := integral_abs_le_weighted hm h2 hx2 hR hl
  have hval : Real.pi * R / (2 * l) + l / 2 * (A + B / R ^ 2) = 2 * l * A := by
    rw [hR2]
    have hpiR : Real.pi * R = 2 * A * l ^ 2 := by rw [hl2]; field_simp
    rw [hpiR]
    field_simp
    ring
  rw [hval] at hbd
  have hI0 : 0 ≤ ∫ x, |h x| := integral_nonneg fun x => abs_nonneg _
  have hRA : R * A = Real.sqrt (A * B) := by
    rw [show A * B = (R * A) ^ 2 by rw [mul_pow, hR2]; field_simp]
    exact (Real.sqrt_sq (by positivity)).symm
  calc (∫ x, |h x|) ^ 2 ≤ (2 * l * A) ^ 2 := pow_le_pow_left₀ hI0 hbd 2
    _ = 4 * l ^ 2 * A ^ 2 := by ring
    _ = 2 * Real.pi * (R * A) := by rw [hl2]; field_simp; ring
    _ = 2 * Real.pi * Real.sqrt (A * B) := by rw [hRA]

/-- Carlson's inequality in Fourier form, with Plancherel as an explicit input: if
`‖ǧ‖₂² = (2π)⁻¹‖g‖₂²` and `‖xǧ‖₂² = (2π)⁻¹‖g′‖₂²` (with `G = ‖g‖₂²`, `G' = ‖g′‖₂²`), then
`‖ǧ‖₁² ≤ ‖g‖₂ ‖g′‖₂`, i.e. `‖ǧ‖_{L¹} ≤ (‖g‖₂‖g′‖₂)^{1/2}` (better than the constant `2/√π`). -/
theorem carlson_of_plancherel {h : ℝ → ℝ} (hm : AEStronglyMeasurable h volume)
    (h2 : Integrable fun x => h x ^ 2) (hx2 : Integrable fun x => (x * h x) ^ 2)
    {G G' : ℝ} (hG : 0 < G) (hG' : 0 < G')
    (hA : ∫ x, h x ^ 2 = (2 * Real.pi)⁻¹ * G) (hB : ∫ x, (x * h x) ^ 2 = (2 * Real.pi)⁻¹ * G') :
    (∫ x, |h x|) ^ 2 ≤ Real.sqrt G * Real.sqrt G' := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hA0 : 0 < ∫ x, h x ^ 2 := by rw [hA]; positivity
  have hB0 : 0 < ∫ x, (x * h x) ^ 2 := by rw [hB]; positivity
  refine (carlson_L1_sq hm h2 hx2 hA0 hB0).trans (le_of_eq ?_)
  rw [hA, hB, show (2 * Real.pi)⁻¹ * G * ((2 * Real.pi)⁻¹ * G') = ((2 * Real.pi)⁻¹) ^ 2 * (G * G')
    by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul hG.le]
  field_simp

end Carlson

/-! ## 4. Abstract assembly of the positive theorem -/

section Assembly

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Dyson expansions under Richardson weights.** If each step power has an expansion
`R_j = ∑_N ε^N T_{N,j}` and the semigroup `U = ∑_N ε^N T_N` with common zeroth term, then
`∑ c_j R_j − U = ∑_N ε^N 𝔇_N`, `𝔇_N = ∑_j c_j T_{N,j} − T_N`, and `𝔇_0 = 0`. -/
theorem richardson_dyson_hasSum (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (W U : V) (T : ℕ → ℕ → V)
    (Tc : ℕ → V) (R : ℕ → V) (hT0 : ∀ j ∈ Finset.Icc 1 m, T 0 j = W) (hTc0 : Tc 0 = W)
    (hR : ∀ j ∈ Finset.Icc 1 m, HasSum (fun N => ε ^ N • T N j) (R j))
    (hU : HasSum (fun N => ε ^ N • Tc N) U) :
    HasSum (fun N => ε ^ N • (∑ j ∈ Finset.Icc 1 m, rich1Weight m j • T N j - Tc N))
        (∑ j ∈ Finset.Icc 1 m, rich1Weight m j • R j - U) ∧
      (∑ j ∈ Finset.Icc 1 m, rich1Weight m j • T 0 j - Tc 0) = 0 := by
  constructor
  · have h1 : HasSum (fun N => ∑ j ∈ Finset.Icc 1 m, rich1Weight m j • ε ^ N • T N j)
        (∑ j ∈ Finset.Icc 1 m, rich1Weight m j • R j) :=
      hasSum_sum fun j hj => (hR j hj).const_smul _
    convert h1.sub hU using 1
    funext N
    rw [smul_sub, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  · rw [Finset.sum_congr rfl fun j hj => by rw [hT0 j hj], ← Finset.sum_smul, sum_rich1Weight hm,
      one_smul, hTc0, sub_self]

/-- `∑_{N=0}^{m} N!/m! ≤ e`. -/
lemma sum_factorial_div_le_exp_one (m : ℕ) :
    ∑ N ∈ Finset.range (m + 1), ((N.factorial : ℝ) / m.factorial) ≤ Real.exp 1 := by
  rw [← Finset.sum_range_reflect]
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (Real.sum_le_exp_of_nonneg zero_le_one (m + 1))
  · rw [one_pow]
    have him : i ≤ m := by have := Finset.mem_range.mp hi; omega
    rw [show m + 1 - 1 - i = m - i by omega]
    have hdvd := Nat.factorial_mul_factorial_dvd_factorial him
    have hle : i.factorial * (m - i).factorial ≤ m.factorial := Nat.le_of_dvd m.factorial_pos hdvd
    have hle' : (i.factorial : ℝ) * (m - i).factorial ≤ m.factorial := by exact_mod_cast hle
    have h1 : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
    have h2 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    rw [div_le_div_iff₀ h2 h1]
    linarith

/-- **One-step assembly.** Let `E = ∑_{N≥1} ε^N 𝔇_N` (e.g. `E = S(τ) − e^{τL}`) with
* tail: `‖𝔇_N‖ ≤ C₀ Λ^m Q^N` for `N > m`, where `|ε|Q ≤ θ < 1` and `Λθ ≤ 1/2`
  (in the application `Λ = 1 + e ≥ ∑|c_j|`, `θ = 1/(4(1+e))`);
* low/high split: `‖𝔇_N‖ ≤ (C₁ m^p (N!/m!) B^N + C₂ H^N) 2^{−m}` for `1 ≤ N ≤ m`, where
  `|ε|B ≤ 1`, `|ε|H ≤ 1/2` (the Hermite–Richardson factor `2^{−m}/m!` times the `N!` from the
  Gaussian prefactor, and the high-frequency part).
Then `‖E‖ ≤ (C₀θ/(1−θ) + e C₁ + 2C₂) m^p 2^{−m}`. -/
theorem one_step_assembly (m : ℕ) (hm : 1 ≤ m) {p ε C₀ C₁ C₂ Λ Q θ B H : ℝ} (hp : 0 ≤ p)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hΛ : 0 ≤ Λ) (hQ : 0 ≤ Q) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hΛθ : Λ * θ ≤ 1 / 2) (hεQ : |ε| * Q ≤ θ) (hB : 0 ≤ B) (hεB : |ε| * B ≤ 1)
    (hH : 0 ≤ H) (hεH : |ε| * H ≤ 1 / 2) (D : ℕ → V) (E : V)
    (hsum : HasSum (fun N => ε ^ N • D N) E) (hD0 : D 0 = 0)
    (hlow : ∀ N, 1 ≤ N → N ≤ m →
      ‖D N‖ ≤ (C₁ * (m : ℝ) ^ p * ((N.factorial : ℝ) / m.factorial) * B ^ N + C₂ * H ^ N) / 2 ^ m)
    (htail : ∀ N, m < N → ‖D N‖ ≤ C₀ * Λ ^ m * Q ^ N) :
    ‖E‖ ≤ (C₀ * θ / (1 - θ) + Real.exp 1 * C₁ + 2 * C₂) * (m : ℝ) ^ p / 2 ^ m := by
  have hmp : (1 : ℝ) ≤ (m : ℝ) ^ p := Real.one_le_rpow (by exact_mod_cast hm) hp
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hε0 : 0 ≤ |ε| := abs_nonneg ε
  set g : ℕ → ℝ := fun N => if m < N then C₀ * Λ ^ m * θ ^ N
    else (C₁ * (m : ℝ) ^ p * ((N.factorial : ℝ) / m.factorial) + C₂ * (1 / 2) ^ N) / 2 ^ m
    with hgdef
  have hlow_nonneg : ∀ N : ℕ,
      0 ≤ (C₁ * (m : ℝ) ^ p * ((N.factorial : ℝ) / m.factorial) + C₂ * (1 / 2) ^ N) / 2 ^ m := by
    intro N; positivity
  have hbound : ∀ N, ‖ε ^ N • D N‖ ≤ g N := by
    intro N
    rw [norm_smul, norm_pow, Real.norm_eq_abs, hgdef]
    by_cases hN : m < N
    · simp only [hN, ↓reduceIte]
      calc |ε| ^ N * ‖D N‖ ≤ |ε| ^ N * (C₀ * Λ ^ m * Q ^ N) := by gcongr; exact htail N hN
        _ = C₀ * Λ ^ m * (|ε| * Q) ^ N := by ring
        _ ≤ C₀ * Λ ^ m * θ ^ N := by gcongr
    · simp only [hN, ↓reduceIte]
      rcases Nat.eq_zero_or_pos N with rfl | hN1
      · rw [hD0, norm_zero, mul_zero]; exact hlow_nonneg 0
      calc |ε| ^ N * ‖D N‖
          ≤ |ε| ^ N * ((C₁ * (m : ℝ) ^ p * ((N.factorial : ℝ) / m.factorial) * B ^ N
              + C₂ * H ^ N) / 2 ^ m) := by gcongr; exact hlow N hN1 (by omega)
        _ = (C₁ * (m : ℝ) ^ p * ((N.factorial : ℝ) / m.factorial) * (|ε| * B) ^ N
              + C₂ * (|ε| * H) ^ N) / 2 ^ m := by ring
        _ ≤ (C₁ * (m : ℝ) ^ p * ((N.factorial : ℝ) / m.factorial) * 1
              + C₂ * (1 / 2) ^ N) / 2 ^ m := by
            have h1 : (|ε| * B) ^ N ≤ 1 := pow_le_one₀ (by positivity) hεB
            have h2 : (|ε| * H) ^ N ≤ (1 / 2) ^ N := pow_le_pow_left₀ (by positivity) hεH N
            gcongr
        _ = _ := by ring
  set c := C₀ * Λ ^ m * θ ^ (m + 1) with hcdef
  have hgeo : HasSum (fun n => g (n + (m + 1))) (c * (1 - θ)⁻¹) := by
    have := (hasSum_geometric_of_lt_one hθ0 hθ1).mul_left c
    convert this using 1
    funext n
    rw [hgdef]
    simp only [show m < n + (m + 1) by omega, ↓reduceIte, hcdef]
    ring
  have hg : HasSum g (c * (1 - θ)⁻¹ + ∑ i ∈ Finset.range (m + 1), g i) :=
    (hasSum_nat_add_iff (m + 1)).mp hgeo
  have hE := hsum.norm_le_of_bounded hg hbound
  have htailb : c * (1 - θ)⁻¹ ≤ C₀ * θ / (1 - θ) * (1 / 2 ^ m) := by
    have h1θ : 0 < 1 - θ := by linarith
    have hΛθ' : (Λ * θ) ^ m ≤ (1 / 2) ^ m := pow_le_pow_left₀ (by positivity) hΛθ m
    calc c * (1 - θ)⁻¹ = C₀ * θ / (1 - θ) * (Λ * θ) ^ m := by
          rw [hcdef]; field_simp; ring
      _ ≤ C₀ * θ / (1 - θ) * (1 / 2) ^ m := by gcongr
      _ = C₀ * θ / (1 - θ) * (1 / 2 ^ m) := by rw [one_div_pow]
  have hfin : ∑ i ∈ Finset.range (m + 1), g i
      ≤ (C₁ * (m : ℝ) ^ p * Real.exp 1 + C₂ * 2) / 2 ^ m := by
    have heq : ∑ i ∈ Finset.range (m + 1), g i
        = (C₁ * (m : ℝ) ^ p * ∑ i ∈ Finset.range (m + 1), ((i.factorial : ℝ) / m.factorial)
          + C₂ * ∑ i ∈ Finset.range (m + 1), (1 / (2 : ℝ)) ^ i) / 2 ^ m := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : ¬ m < i := by have := Finset.mem_range.mp hi; omega
      rw [hgdef]; simp only [this, ↓reduceIte]
    rw [heq]
    gcongr
    · exact sum_factorial_div_le_exp_one m
    · exact sum_geometric_two_le _
  calc ‖E‖ ≤ c * (1 - θ)⁻¹ + ∑ i ∈ Finset.range (m + 1), g i := hE
    _ ≤ C₀ * θ / (1 - θ) * (1 / 2 ^ m) + (C₁ * (m : ℝ) ^ p * Real.exp 1 + C₂ * 2) / 2 ^ m :=
        add_le_add htailb hfin
    _ ≤ C₀ * θ / (1 - θ) * ((m : ℝ) ^ p / 2 ^ m)
          + (C₁ * (m : ℝ) ^ p * Real.exp 1 + C₂ * 2 * (m : ℝ) ^ p) / 2 ^ m := by
        have h1θ : 0 < 1 - θ := by linarith
        refine add_le_add (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hmp h2m.le) (by positivity)) ?_
        refine div_le_div_of_nonneg_right ?_ h2m.le
        nlinarith
    _ = (C₀ * θ / (1 - θ) + Real.exp 1 * C₁ + 2 * C₂) * (m : ℝ) ^ p / 2 ^ m := by ring

end Assembly

/-! ## 5. Depth rule `m(τ) = ⌊(κ/τ)^{1/3}⌋` and the telescoped rate -/

section Rate

/-- The Richardson depth `m(τ) = ⌊(κ/τ)^{1/3}⌋`. -/
noncomputable def depth (κ τ : ℝ) : ℕ := ⌊(κ / τ) ^ ((1 : ℝ) / 3)⌋₊

lemma one_le_depth {κ τ : ℝ} (hτ : 0 < τ) (hτκ : τ ≤ κ) : 1 ≤ depth κ τ := by
  have hκτ : 1 ≤ κ / τ := (one_le_div hτ).mpr hτκ
  have hx1 : 1 ≤ (κ / τ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hκτ (by norm_num)
  exact Nat.le_floor (by exact_mod_cast hx1)

/-- `(m+1)^k ≤ K 2^m` for a constant `K = K(k)`. -/
lemma exists_pow_le_two_pow (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, ((m : ℝ) + 1) ^ k ≤ K * 2 ^ m := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)).comp
    (tendsto_add_atTop_nat 1)
  obtain ⟨K, hK⟩ := ht.bddAbove_range
  refine ⟨2 * max K 0, by positivity, fun m => ?_⟩
  have hm := hK ⟨m, rfl⟩
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one] at hm
  rw [div_le_iff₀ (by positivity)] at hm
  calc ((m : ℝ) + 1) ^ k ≤ K * 2 ^ (m + 1) := hm
    _ ≤ max K 0 * 2 ^ (m + 1) := by gcongr; exact le_max_left _ _
    _ = 2 * max K 0 * 2 ^ m := by ring

/-- `(m+1)^3 m^p ≤ K 2^m` for a constant `K = K(p)`. -/
lemma exists_rpow_le_two_pow {p : ℝ} (hp : 0 ≤ p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, ((m : ℝ) + 1) ^ 3 * (m : ℝ) ^ p ≤ K * 2 ^ m := by
  obtain ⟨K, hK0, hK⟩ := exists_pow_le_two_pow (3 + ⌈p⌉₊)
  refine ⟨K, hK0, fun m => ?_⟩
  have h1 : (m : ℝ) ^ p ≤ ((m : ℝ) + 1) ^ (⌈p⌉₊ : ℝ) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg m) (by linarith) hp).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
        (Nat.le_ceil p))
  rw [Real.rpow_natCast] at h1
  calc ((m : ℝ) + 1) ^ 3 * (m : ℝ) ^ p ≤ ((m : ℝ) + 1) ^ 3 * ((m : ℝ) + 1) ^ ⌈p⌉₊ := by
        gcongr
    _ = ((m : ℝ) + 1) ^ (3 + ⌈p⌉₊) := by rw [pow_add]
    _ ≤ K * 2 ^ m := hK m

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]

/-- **Telescoped rate.** Let `U` be a contraction semigroup and suppose the one-step defect
satisfies `‖S(τ) − U(τ)‖ ≤ C m^p 2^{−m}` with `m = m(τ) = ⌊(κ/τ)^{1/3}⌋` for `0 < τ ≤ κ`.
Then, with `x = (κn/t)^{1/3}`,
`‖S(t/n)ⁿ − U(t)‖ ≤ 2C e^{CKt/κ} · n · x^p · 2^{−x}` whenever `t/n ≤ κ`. -/
theorem rate_of_defect (U S : ℝ → 𝔸) (hU0 : U 0 = 1)
    (hUadd : ∀ s s', 0 ≤ s → 0 ≤ s' → U (s + s') = U s * U s')
    (hUbd : ∀ s, 0 ≤ s → ‖U s‖ ≤ 1) {κ C p : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hdef : ∀ τ, 0 < τ → τ ≤ κ →
      ‖S τ - U τ‖ ≤ C * (depth κ τ : ℝ) ^ p / 2 ^ depth κ τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → ∀ n : ℕ, 0 < n → t / n ≤ κ →
      ‖S (t / n) ^ n - U t‖ ≤ 2 * C * Real.exp (C * K * t / κ) * n
        * ((κ * n / t) ^ ((1 : ℝ) / 3)) ^ p * (2 : ℝ) ^ (-(κ * n / t) ^ ((1 : ℝ) / 3)) := by
  obtain ⟨K, hK0, hK⟩ := exists_rpow_le_two_pow hp
  refine ⟨K, hK0, fun t ht n hn htn => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set τ := t / n with hτdef
  have hτ : 0 < τ := div_pos ht hnR
  have hκτ_eq : κ / τ = κ * n / t := by rw [hτdef]; field_simp
  set x := (κ / τ) ^ ((1 : ℝ) / 3) with hxdef
  have hx : (κ * n / t) ^ ((1 : ℝ) / 3) = x := by rw [hxdef, hκτ_eq]
  rw [hx]
  set m := depth κ τ with hmdef
  have hx0 : 0 ≤ x := by positivity
  have hmx : (m : ℝ) ≤ x := Nat.floor_le hx0
  have hxm : x < m + 1 := Nat.lt_floor_add_one x
  have hx3 : x ^ 3 = κ / τ := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  set δ := ‖S τ - U τ‖ with hδdef
  have hδ : δ ≤ C * (m : ℝ) ^ p / 2 ^ m := hdef τ hτ htn
  have hδ0 : 0 ≤ δ := norm_nonneg _
  -- the number of steps is at most `t (m+1)^3 / κ`
  have hn_le : (n : ℝ) ≤ t * ((m : ℝ) + 1) ^ 3 / κ := by
    have h1 : (n : ℝ) = t * (κ / τ) / κ := by rw [hκτ_eq]; field_simp
    rw [h1, ← hx3]
    gcongr
  have hnδ : (n : ℝ) * δ ≤ C * K * t / κ := by
    calc (n : ℝ) * δ ≤ t * ((m : ℝ) + 1) ^ 3 / κ * (C * (m : ℝ) ^ p / 2 ^ m) :=
          mul_le_mul hn_le hδ hδ0 (by positivity)
      _ = t * C / κ * ((((m : ℝ) + 1) ^ 3 * (m : ℝ) ^ p) / 2 ^ m) := by ring
      _ ≤ t * C / κ * K := by
          gcongr
          rw [div_le_iff₀ (by positivity)]; exact hK m
      _ = C * K * t / κ := by ring
  -- telescoping
  have hSa : ‖S τ‖ ≤ Real.exp δ := by
    have h1 : ‖S τ‖ ≤ ‖U τ‖ + δ := by
      calc ‖S τ‖ = ‖U τ + (S τ - U τ)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith [hUbd τ hτ.le, Real.add_one_le_exp δ]
  have hUb : ∀ j : ℕ, ‖U τ ^ j‖ ≤ Real.exp (δ * j) := by
    intro j
    rw [semigroup_pow_eq U hU0 hUadd hτ.le]
    exact (hUbd _ (by positivity)).trans (Real.one_le_exp (by positivity))
  have htel := norm_pow_sub_pow_le_exp hδ0 hSa hUb n
  have hUt : U t = U τ ^ n := by
    rw [semigroup_pow_eq U hU0 hUadd hτ.le]; congr 1; rw [hτdef]; field_simp
  rw [hUt]
  -- comparison of `m` with `x`
  have hmp : (m : ℝ) ^ p ≤ x ^ p := Real.rpow_le_rpow (Nat.cast_nonneg m) hmx hp
  have h2m : (1 : ℝ) / 2 ^ m ≤ 2 * (2 : ℝ) ^ (-x) := by
    rw [Real.rpow_neg (by norm_num)]
    have : (2 : ℝ) ^ x ≤ 2 * 2 ^ m := by
      calc (2 : ℝ) ^ x ≤ (2 : ℝ) ^ ((m : ℝ) + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hxm.le
        _ = 2 * 2 ^ m := by
            rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast]; ring
    rw [div_le_iff₀ (by positivity)]
    have h2x : 0 < (2 : ℝ) ^ x := by positivity
    calc (1 : ℝ) = (2 : ℝ) ^ x * ((2 : ℝ) ^ x)⁻¹ := by field_simp
      _ ≤ 2 * 2 ^ m * ((2 : ℝ) ^ x)⁻¹ := by gcongr
      _ = 2 * ((2 : ℝ) ^ x)⁻¹ * 2 ^ m := by ring
  calc ‖S τ ^ n - U τ ^ n‖ ≤ n * Real.exp (δ * n) * δ := htel
    _ ≤ n * Real.exp (C * K * t / κ) * (C * (m : ℝ) ^ p * (1 / 2 ^ m)) := by
        gcongr
        · rw [mul_comm]; exact hnδ
        · rw [mul_one_div]; exact hδ
    _ ≤ n * Real.exp (C * K * t / κ) * (C * x ^ p * (2 * (2 : ℝ) ^ (-x))) := by
        gcongr
    _ = 2 * C * Real.exp (C * K * t / κ) * n * x ^ p * (2 : ℝ) ^ (-x) := by ring

/-- **Assembly of the positive theorem.** Suppose that for every `0 < τ ≤ κ` the one-step error
`S(τ) − U(τ)` has a Dyson-type expansion `∑_{N≥1} ε^N 𝔇_N(τ)` obeying the tail and
low/high-split bounds of `one_step_assembly` with depth `m = m(τ)` and uniform constants.
Then the Chernoff products converge at the rate `n · x^p · 2^{−x}`, `x = (κn/t)^{1/3}`. -/
theorem rate_of_branch_bounds [NormedAlgebra ℝ 𝔸] (U S : ℝ → 𝔸) (hU0 : U 0 = 1)
    (hUadd : ∀ s s', 0 ≤ s → 0 ≤ s' → U (s + s') = U s * U s')
    (hUbd : ∀ s, 0 ≤ s → ‖U s‖ ≤ 1) {κ p ε C₀ C₁ C₂ Λ Q θ B H : ℝ} (hκ : 0 < κ) (hp : 0 ≤ p)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hΛ : 0 ≤ Λ) (hQ : 0 ≤ Q) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hΛθ : Λ * θ ≤ 1 / 2) (hεQ : |ε| * Q ≤ θ) (hB : 0 ≤ B) (hεB : |ε| * B ≤ 1)
    (hH : 0 ≤ H) (hεH : |ε| * H ≤ 1 / 2)
    (hbranch : ∀ τ, 0 < τ → τ ≤ κ → ∃ D : ℕ → 𝔸,
      HasSum (fun N => ε ^ N • D N) (S τ - U τ) ∧ D 0 = 0 ∧
      (∀ N, 1 ≤ N → N ≤ depth κ τ →
        ‖D N‖ ≤ (C₁ * (depth κ τ : ℝ) ^ p * ((N.factorial : ℝ) / (depth κ τ).factorial) * B ^ N
          + C₂ * H ^ N) / 2 ^ depth κ τ) ∧
      (∀ N, depth κ τ < N → ‖D N‖ ≤ C₀ * Λ ^ depth κ τ * Q ^ N)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → ∀ n : ℕ, 0 < n → t / n ≤ κ →
      ‖S (t / n) ^ n - U t‖
        ≤ 2 * (C₀ * θ / (1 - θ) + Real.exp 1 * C₁ + 2 * C₂)
          * Real.exp ((C₀ * θ / (1 - θ) + Real.exp 1 * C₁ + 2 * C₂) * K * t / κ) * n
          * ((κ * n / t) ^ ((1 : ℝ) / 3)) ^ p * (2 : ℝ) ^ (-(κ * n / t) ^ ((1 : ℝ) / 3)) := by
  have h1θ : 0 < 1 - θ := by linarith
  refine rate_of_defect U S hU0 hUadd hUbd hκ (by positivity) hp fun τ hτ hτκ => ?_
  obtain ⟨D, hD, hD0, hlow, htail⟩ := hbranch τ hτ hτκ
  have := one_step_assembly (V := 𝔸) (depth κ τ) (one_le_depth hτ hτκ) hp hC₀ hC₁ hC₂ hΛ hQ hθ0
    hθ1 hΛθ hεQ hB hεB hH hεH D (S τ - U τ) hD hD0 hlow htail
  rw [mul_div_assoc] at this ⊢
  exact this

end Rate

end RemizovProblem30Positive
