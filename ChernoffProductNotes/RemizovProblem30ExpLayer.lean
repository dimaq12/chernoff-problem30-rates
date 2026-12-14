import Mathlib
import ChernoffProductNotes.RemizovProblem30Positive

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false
set_option linter.unusedVariables false

/-!
# Remizov's Problem 30: the exponential-depth assembly layer

`RemizovProblem30Positive` assembles the positive theorem with the stretched-exponential depth
`⌊(κ/τ)^{1/3}⌋`. This file provides the analytic lemmas and the abstract assembly for the
exponential depth `depthLin κ τ = ⌊κ/τ⌋` (rates `n^{p+1} 2^{−κn/t}`, hence `M_q q^{−n}` for every
`1 < q < 2^{κ/t}`). The PDE inputs (the Fourier/Hermite–Genocchi branch bounds) enter only as
explicit hypotheses of `one_step_assembly_exp` / `exp_rate_of_branch_bounds`; everything else is
proved here.

* `kernel_norm_ge_sector`: `|∏_{j=1}^m (1 − j u)| ≥ m! (c|u|)^m` whenever `c|u| ≤ |Im u|`, `c ≥ 0`.
* `pow_sub_mul_pow_div_factorial_le_exp`: `N^{m−N} m^N / m! ≤ e^m` for `N ≤ m`.
* `gaussian_monomial_sup_bound_sharp`: `X^n e^{−γX²} ≤ (n/(2eγ))^{n/2}` (`n ≥ 1`, `X ≥ 0`), and
  `gaussian_monomial_sup_bound`: `X^n e^{−γX²} ≤ (m/(eγ))^{n/2}` for `n ≤ 2m` (all `n`, incl. `0`).
* `one_step_assembly_exp`: half-depth split of a Dyson expansion
  `E = ∑_{N≥1} ε^N D_N`: tail bounds `|ε|^N‖D_N‖ ≤ C₀ L^m x₀^N` for `N > ⌊m/2⌋`, `L ≥ 1`,
  `L² x₀ ≤ 1/4`, and branch bounds `|ε|^N‖D_N‖ ≤ C₁ m^q ρ^m` for `1 ≤ N ≤ ⌊m/2⌋`, `ρ ≤ 1/2`, give
  `‖E‖ ≤ (4C₀/3 + C₁/2) m^{q+1} 2^{−m}` (in the application `L = 1 + e`, `ρ = eΛθ_B`).
  `one_step_assembly_exp_offset`: the same with the Dyson cutoff `N₀ = ⌊(m − k₀)/2⌋`
  (`1 ≤ k₀ ≤ m`, so `2N + k₀ ≤ m` on the branch range), with tail factor `(2L)^{k₀−1}`:
  `‖E‖ ≤ ((4/3)C₀(2L)^{k₀−1} + C₁/2) m^{q+1} 2^{−m}`.
* `exp_rate_of_defect`: for a contraction semigroup `U` in a normed ring and a one-step defect
  `‖S(τ) − U(τ)‖ ≤ C m^p 2^{−m}`, `m = ⌊κ/τ⌋`, on `0 < τ ≤ κ/m₀`: power stability
  `‖S(τ)^k‖ ≤ e^{CK kτ/κ}` and the rate
  `‖S(t/n)^n − U(t)‖ ≤ 2C e^{CKt/κ} n (κn/t)^p 2^{−κn/t}`.
* `norm_pow_le_of_sub`, `exp_rate_of_defect_bdd`: the same for a bounded semigroup `‖U(s)‖ ≤ M`,
  with `‖S(t/n)^n − U(t)‖ ≤ 2M²C e^{MCKt/κ} n (κn/t)^p 2^{−κn/t}`.
* `exp_rate_of_defect_full_interval`: adding a bound `‖S(τ)‖ ≤ B` on the coarse steps
  `κ/m₀ < τ ≤ T` gives `sup_{kτ ≤ T} ‖S(τ)^k‖ < ∞` and the rate
  `‖S(t/n)^n − U(t)‖ ≤ K' n (κn/t)^p 2^{−κn/t}` for all `n ≥ 1`, `t ∈ (0, T]`.
* `exp_rate_geometric_q`, `exp_rate_geometric_q_smul`: for `1 < q < 2^{κ/t}`,
  `‖S(t/n)^n − U(t)‖ ≤ M_q q^{−n}` for large `n` (and on every normed `𝔸`-module).
* `exp_rate_of_branch_bounds`: the composition with `one_step_assembly_exp`.
-/

namespace RemizovProblem30ExpLayer

open Filter Topology Set
open RemizovProblem30Core RemizovProblem30Positive

/-! ## Analytic lemmas -/

section Analytic

/-- **Sector lower bound for the Hermite–Richardson kernel.** If `c ≥ 0` and `c‖u‖ ≤ |Im u|`
(i.e. `u` lies in a sector around `iℝ`), then `m! (c‖u‖)^m ≤ ‖∏_{j=1}^m (1 − j u)‖`. For the
sector `|arg u ∓ π/2| ≤ π/6` around `iℝ`, `c = cos(π/6) = √3/2`. -/
theorem kernel_norm_ge_sector (m : ℕ) {u : ℂ} {c : ℝ} (hc : 0 ≤ c) (hu : c * ‖u‖ ≤ |u.im|) :
    (m.factorial : ℝ) * (c * ‖u‖) ^ m ≤ ‖∏ j ∈ Finset.Icc 1 m, (1 - (j : ℂ) * u)‖ := by
  rw [norm_prod]
  have heq : (m.factorial : ℝ) * (c * ‖u‖) ^ m = ∏ j ∈ Finset.Icc 1 m, ((j : ℝ) * (c * ‖u‖)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, add_tsub_cancel_right,
      prod_Icc_natCast_eq_factorial]
  rw [heq]
  refine Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => ?_)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have him : (1 - (j : ℂ) * u).im = -((j : ℝ) * u.im) := by simp
  calc (j : ℝ) * (c * ‖u‖) ≤ (j : ℝ) * |u.im| := mul_le_mul_of_nonneg_left hu hj0
    _ = |(1 - (j : ℂ) * u).im| := by rw [him, abs_neg, abs_mul, abs_of_nonneg hj0]
    _ ≤ ‖1 - (j : ℂ) * u‖ := Complex.abs_im_le_norm _

/-- **Frequency-budget factorial bound**: `N^{m−N} m^N / m! ≤ e^m` for `N ≤ m`
(`N! N^{m−N} ≤ m!` and `m^N/N! ≤ e^m`). -/
theorem pow_sub_mul_pow_div_factorial_le_exp {m N : ℕ} (hNm : N ≤ m) :
    ((N : ℝ) ^ (m - N) * (m : ℝ) ^ N) / (m.factorial : ℝ) ≤ Real.exp m := by
  have hfac : (N.factorial : ℝ) * (N : ℝ) ^ (m - N) ≤ m.factorial := by
    have h1 := Nat.factorial_mul_pow_le_factorial (m := N) (n := m - N)
    rw [Nat.add_sub_cancel' hNm] at h1
    have h1' : (N.factorial : ℝ) * ((N : ℝ) + 1) ^ (m - N) ≤ m.factorial := by exact_mod_cast h1
    refine le_trans ?_ h1'
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _)
      (by positivity)
  have hN : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hM : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  calc ((N : ℝ) ^ (m - N) * (m : ℝ) ^ N) / (m.factorial : ℝ) ≤ (m : ℝ) ^ N / N.factorial := by
        rw [div_le_div_iff₀ hM hN]
        calc (N : ℝ) ^ (m - N) * (m : ℝ) ^ N * N.factorial
            = (m : ℝ) ^ N * (N.factorial * (N : ℝ) ^ (m - N)) := by ring
          _ ≤ (m : ℝ) ^ N * m.factorial := by gcongr
    _ ≤ Real.exp m := Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg m) N

/-- **Gaussian monomial bound, sharp form**: `X^n e^{−γX²} ≤ (n/(2eγ))^{n/2}` for `n ≥ 1`,
`X ≥ 0`, `γ > 0` (the maximum, attained at `X² = n/(2γ)`). -/
theorem gaussian_monomial_sup_bound_sharp {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) {X : ℝ}
    (hX : 0 ≤ X) :
    X ^ n * Real.exp (-γ * X ^ 2) ≤ ((n : ℝ) / (2 * Real.exp 1 * γ)) ^ ((n : ℝ) / 2) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set z : ℝ := 2 * γ / n * X ^ 2 with hz
  set w : ℝ := X ^ 2 * Real.exp (-z) with hw
  have hw0 : 0 ≤ w := by positivity
  have hzle : z ≤ Real.exp (z - 1) := by linarith [Real.add_one_le_exp (z - 1)]
  have hwle : w ≤ (n : ℝ) / (2 * Real.exp 1 * γ) := by
    have h1 : z * Real.exp (-z) ≤ Real.exp (-1) := by
      have := mul_le_mul_of_nonneg_right hzle (Real.exp_pos (-z)).le
      rwa [← Real.exp_add, show z - 1 + -z = -1 by ring] at this
    have hX2 : X ^ 2 = (n : ℝ) / (2 * γ) * z := by
      rw [hz]; field_simp
    rw [hw, hX2, mul_assoc]
    calc (n : ℝ) / (2 * γ) * (z * Real.exp (-z)) ≤ (n : ℝ) / (2 * γ) * Real.exp (-1) := by
          gcongr
      _ = (n : ℝ) / (2 * Real.exp 1 * γ) := by
          rw [Real.exp_neg]; field_simp
  have hpow : w ^ ((n : ℝ) / 2) = X ^ n * Real.exp (-γ * X ^ 2) := by
    rw [hw, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 1
    · rw [← Real.rpow_natCast X 2, ← Real.rpow_mul hX, ← Real.rpow_natCast X n]
      congr 1
      push_cast
      ring
    · congr 1
      rw [hz]
      field_simp
  rw [← hpow]
  exact Real.rpow_le_rpow hw0 hwle (by positivity)

/-- **Gaussian monomial bound** (`lem:budget`): `X^n e^{−γX²} ≤ (m/(eγ))^{n/2}` for every
`n ≤ 2m`, `X ≥ 0`, `γ > 0` (for `n = 0` both sides are `≤ 1 = …^0`). -/
theorem gaussian_monomial_sup_bound {γ : ℝ} (hγ : 0 < γ) {n m : ℕ} (hnm : n ≤ 2 * m) (X : ℝ)
    (hX : 0 ≤ X) :
    X ^ n * Real.exp (-γ * X ^ 2) ≤ ((m : ℝ) / (Real.exp 1 * γ)) ^ ((n : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, one_mul, Nat.cast_zero, zero_div, Real.rpow_zero]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg X])
  · refine (gaussian_monomial_sup_bound_sharp hγ hn hX).trans
      (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
    have h : (n : ℝ) ≤ 2 * m := by exact_mod_cast hnm
    have heγ : 0 < Real.exp 1 * γ := mul_pos (Real.exp_pos 1) hγ
    rw [div_le_div_iff₀ (by positivity) heγ]
    nlinarith

end Analytic

/-! ## Exponential depth and the one-step assembly -/

section Assembly

/-- The exponential Richardson depth `m(τ) = ⌊κ/τ⌋`. -/
noncomputable def depthLin (κ τ : ℝ) : ℕ := ⌊κ / τ⌋₊

lemma one_le_depthLin {κ τ : ℝ} (hτ : 0 < τ) (hτκ : τ ≤ κ) : 1 ≤ depthLin κ τ :=
  Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hτ).mpr hτκ)

lemma lt_depthLin_add_one {κ τ : ℝ} (hτ : 0 < τ) : κ < τ * ((depthLin κ τ : ℝ) + 1) := by
  have := Nat.lt_floor_add_one (κ / τ)
  rw [div_lt_iff₀ hτ, mul_comm] at this
  exact this

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **One-step assembly at exponential depth (half-depth split).** Let
`E = ∑_N ε^N D_N` with `D_0 = 0`, `m ≥ 1`, `N₀ = ⌊m/2⌋`, and
* tail: `|ε|^N ‖D_N‖ ≤ C₀ L^m x₀^N` for `N > N₀`, where `L ≥ 1`, `x₀ ≥ 0`, `L² x₀ ≤ 1/4`;
* branch: `|ε|^N ‖D_N‖ ≤ C₁ m^q ρ^m` for `1 ≤ N ≤ N₀`, where `0 ≤ ρ ≤ 1/2`.
Then `‖E‖ ≤ (4C₀/3 + C₁/2) m^{q+1} / 2^m`. -/
theorem one_step_assembly_exp (m : ℕ) (hm : 1 ≤ m) {q ε C₀ C₁ L x₀ ρ : ℝ} (hq : 0 ≤ q)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hL : 1 ≤ L) (hx₀ : 0 ≤ x₀) (hLx : L ^ 2 * x₀ ≤ 1 / 4)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) (D : ℕ → V) (E : V)
    (hsum : HasSum (fun N => ε ^ N • D N) E) (hD0 : D 0 = 0)
    (hbranch : ∀ N, 1 ≤ N → N ≤ m / 2 → |ε| ^ N * ‖D N‖ ≤ C₁ * (m : ℝ) ^ q * ρ ^ m)
    (htail : ∀ N, m / 2 < N → |ε| ^ N * ‖D N‖ ≤ C₀ * L ^ m * x₀ ^ N) :
    ‖E‖ ≤ (4 / 3 * C₀ + C₁ / 2) * (m : ℝ) ^ (q + 1) / 2 ^ m := by
  set N₀ := m / 2 with hN₀def
  set K := C₁ * (m : ℝ) ^ q * ρ ^ m with hK
  have hK0 : 0 ≤ K := by positivity
  have hx₀1 : x₀ ≤ 1 / 4 := by
    have : x₀ ≤ L ^ 2 * x₀ := le_mul_of_one_le_left hx₀ (one_le_pow₀ hL)
    linarith
  set g : ℕ → ℝ := fun N => if N₀ < N then C₀ * L ^ m * x₀ ^ N else if N = 0 then 0 else K
    with hg
  have hbound : ∀ N, ‖ε ^ N • D N‖ ≤ g N := by
    intro N
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    by_cases hN : N₀ < N
    · simp only [hg, hN, ↓reduceIte]; exact htail N hN
    · by_cases hN0 : N = 0
      · subst hN0; simp [hg, hD0]
      · simp only [hg, hN, hN0, ↓reduceIte]
        exact hbranch N (Nat.one_le_iff_ne_zero.mpr hN0) (not_lt.mp hN)
  set c := C₀ * L ^ m * x₀ ^ (N₀ + 1) with hc
  have hgeo : HasSum (fun n => g (n + (N₀ + 1))) (c * (1 - x₀)⁻¹) := by
    have := (hasSum_geometric_of_lt_one hx₀ (by linarith)).mul_left c
    convert this using 1
    funext n
    simp only [hg, show N₀ < n + (N₀ + 1) by omega, ↓reduceIte, hc]
    ring
  have hgs : HasSum g (c * (1 - x₀)⁻¹ + ∑ i ∈ Finset.range (N₀ + 1), g i) :=
    (hasSum_nat_add_iff (N₀ + 1)).mp hgeo
  have hE := hsum.norm_le_of_bounded hgs hbound
  have hfin : ∑ i ∈ Finset.range (N₀ + 1), g i = N₀ * K := by
    rw [Finset.sum_range_succ']
    have h0 : g 0 = 0 := by simp [hg]
    rw [h0, add_zero]
    have hi : ∀ i ∈ Finset.range N₀, g (i + 1) = K := by
      intro i hi
      have hi' : ¬ N₀ < i + 1 := by have := Finset.mem_range.mp hi; omega
      simp [hg, hi']
    rw [Finset.sum_congr rfl hi, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have htailc : L ^ m * x₀ ^ (N₀ + 1) ≤ 1 / 2 ^ m := by
    have h4 : ((1 : ℝ) / 4) ^ m = (1 / 2 ^ m) ^ 2 := by
      rw [← one_div_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hsq : (L ^ m * x₀ ^ (N₀ + 1)) ^ 2 ≤ (1 / 2 ^ m) ^ 2 := by
      have hpow : x₀ ^ (2 * (N₀ + 1)) ≤ x₀ ^ m :=
        pow_le_pow_of_le_one hx₀ (by linarith) (by omega)
      calc (L ^ m * x₀ ^ (N₀ + 1)) ^ 2 = (L ^ 2) ^ m * x₀ ^ (2 * (N₀ + 1)) := by ring
        _ ≤ (L ^ 2) ^ m * x₀ ^ m := by gcongr
        _ = (L ^ 2 * x₀) ^ m := by ring
        _ ≤ (1 / 4) ^ m := pow_le_pow_left₀ (by positivity) hLx m
        _ = (1 / 2 ^ m) ^ 2 := h4
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmq1 : (m : ℝ) ^ (q + 1) = (m : ℝ) ^ q * m := Real.rpow_add_one (by positivity) q
  have hone : (1 : ℝ) ≤ (m : ℝ) ^ (q + 1) := Real.one_le_rpow hmR (by linarith)
  have hρm : ρ ^ m ≤ 1 / 2 ^ m := by
    rw [← one_div_pow]; exact pow_le_pow_left₀ hρ0 hρ m
  have hN₀ : (N₀ : ℝ) ≤ m / 2 := by
    rw [hN₀def]; exact_mod_cast Nat.cast_div_le
  have hA : c * (1 - x₀)⁻¹ ≤ 4 / 3 * C₀ * (1 / 2 ^ m) := by
    have h1x : (1 - x₀)⁻¹ ≤ 4 / 3 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) (by linarith : (3 : ℝ) / 4 ≤ 1 - x₀)
      norm_num at this ⊢; linarith
    calc c * (1 - x₀)⁻¹ = C₀ * (L ^ m * x₀ ^ (N₀ + 1)) * (1 - x₀)⁻¹ := by rw [hc]; ring
      _ ≤ C₀ * (1 / 2 ^ m) * (4 / 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left htailc hC₀) h1x
            (inv_nonneg.mpr (by linarith)) (by positivity)
      _ = 4 / 3 * C₀ * (1 / 2 ^ m) := by ring
  have hB : (N₀ : ℝ) * K ≤ C₁ / 2 * (m : ℝ) ^ (q + 1) * (1 / 2 ^ m) := by
    calc (N₀ : ℝ) * K ≤ (m / 2) * (C₁ * (m : ℝ) ^ q * (1 / 2 ^ m)) := by
          rw [hK]; gcongr
      _ = C₁ / 2 * (m : ℝ) ^ (q + 1) * (1 / 2 ^ m) := by rw [hmq1]; ring
  have h3 : 4 / 3 * C₀ * (1 / 2 ^ m) ≤ 4 / 3 * C₀ * ((m : ℝ) ^ (q + 1) * (1 / 2 ^ m)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_mul_of_one_le_left (by positivity) hone
  calc ‖E‖ ≤ c * (1 - x₀)⁻¹ + ∑ i ∈ Finset.range (N₀ + 1), g i := hE
    _ ≤ 4 / 3 * C₀ * ((m : ℝ) ^ (q + 1) * (1 / 2 ^ m))
          + C₁ / 2 * (m : ℝ) ^ (q + 1) * (1 / 2 ^ m) := by rw [hfin]; linarith
    _ = (4 / 3 * C₀ + C₁ / 2) * (m : ℝ) ^ (q + 1) / 2 ^ m := by ring

/-- **One-step assembly with an offset Dyson cutoff.** Same as `one_step_assembly_exp`, but the
branch range is `1 ≤ N ≤ N₀ := ⌊(m − k₀)/2⌋` (so `2N + k₀ ≤ m` on it, as needed by branch
estimates valid for `m ≥ N + k + k₀` with `k ≤ N`), where `1 ≤ k₀ ≤ m`:
* tail: `|ε|^N ‖D_N‖ ≤ C₀ L^m x₀^N` for `N > N₀`, `L ≥ 1`, `x₀ ≥ 0`, `L² x₀ ≤ 1/4`;
* branch: `|ε|^N ‖D_N‖ ≤ C₁ m^q ρ^m` for `1 ≤ N ≤ N₀`, `0 ≤ ρ ≤ 1/2`.
Then `‖E‖ ≤ ((4/3) C₀ (2L)^{k₀−1} + C₁/2) m^{q+1} / 2^m`. For `k₀ = 2` (cutoff `⌊(m−2)/2⌋`) the
tail factor is `2L`, for `k₀ = 3` (cutoff `⌊(m−3)/2⌋`) it is `4L²`. -/
theorem one_step_assembly_exp_offset (m k₀ : ℕ) (hm : 1 ≤ m) (hk₀ : 1 ≤ k₀) (hk₀m : k₀ ≤ m)
    {q ε C₀ C₁ L x₀ ρ : ℝ} (hq : 0 ≤ q)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hL : 1 ≤ L) (hx₀ : 0 ≤ x₀) (hLx : L ^ 2 * x₀ ≤ 1 / 4)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) (D : ℕ → V) (E : V)
    (hsum : HasSum (fun N => ε ^ N • D N) E) (hD0 : D 0 = 0)
    (hbranch : ∀ N, 1 ≤ N → N ≤ (m - k₀) / 2 → |ε| ^ N * ‖D N‖ ≤ C₁ * (m : ℝ) ^ q * ρ ^ m)
    (htail : ∀ N, (m - k₀) / 2 < N → |ε| ^ N * ‖D N‖ ≤ C₀ * L ^ m * x₀ ^ N) :
    ‖E‖ ≤ (4 / 3 * C₀ * (2 * L) ^ (k₀ - 1) + C₁ / 2) * (m : ℝ) ^ (q + 1) / 2 ^ m := by
  set N₀ := (m - k₀) / 2 with hN₀def
  set K := C₁ * (m : ℝ) ^ q * ρ ^ m with hK
  have hK0 : 0 ≤ K := by positivity
  have hx₀1 : x₀ ≤ 1 / 4 := by
    have : x₀ ≤ L ^ 2 * x₀ := le_mul_of_one_le_left hx₀ (one_le_pow₀ hL)
    linarith
  set g : ℕ → ℝ := fun N => if N₀ < N then C₀ * L ^ m * x₀ ^ N else if N = 0 then 0 else K
    with hg
  have hbound : ∀ N, ‖ε ^ N • D N‖ ≤ g N := by
    intro N
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    by_cases hN : N₀ < N
    · simp only [hg, hN, ↓reduceIte]; exact htail N hN
    · by_cases hN0 : N = 0
      · subst hN0; simp [hg, hD0]
      · simp only [hg, hN, hN0, ↓reduceIte]
        exact hbranch N (Nat.one_le_iff_ne_zero.mpr hN0) (not_lt.mp hN)
  set c := C₀ * L ^ m * x₀ ^ (N₀ + 1) with hc
  have hgeo : HasSum (fun n => g (n + (N₀ + 1))) (c * (1 - x₀)⁻¹) := by
    have := (hasSum_geometric_of_lt_one hx₀ (by linarith)).mul_left c
    convert this using 1
    funext n
    simp only [hg, show N₀ < n + (N₀ + 1) by omega, ↓reduceIte, hc]
    ring
  have hgs : HasSum g (c * (1 - x₀)⁻¹ + ∑ i ∈ Finset.range (N₀ + 1), g i) :=
    (hasSum_nat_add_iff (N₀ + 1)).mp hgeo
  have hE := hsum.norm_le_of_bounded hgs hbound
  have hfin : ∑ i ∈ Finset.range (N₀ + 1), g i = N₀ * K := by
    rw [Finset.sum_range_succ']
    have h0 : g 0 = 0 := by simp [hg]
    rw [h0, add_zero]
    have hi : ∀ i ∈ Finset.range N₀, g (i + 1) = K := by
      intro i hi
      have hi' : ¬ N₀ < i + 1 := by have := Finset.mem_range.mp hi; omega
      simp [hg, hi']
    rw [Finset.sum_congr rfl hi, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  set j := k₀ - 1 with hjdef
  set e := m - j with hedef
  have hmje : m = j + e := by omega
  have hexp : e ≤ 2 * (N₀ + 1) := by omega
  have htailc : L ^ m * x₀ ^ (N₀ + 1) ≤ (2 * L) ^ j / 2 ^ m := by
    have hsq : (L ^ m * x₀ ^ (N₀ + 1)) ^ 2 ≤ ((2 * L) ^ j / 2 ^ m) ^ 2 := by
      have hpow : x₀ ^ (2 * (N₀ + 1)) ≤ x₀ ^ e :=
        pow_le_pow_of_le_one hx₀ (by linarith) hexp
      have hrhs : ((2 * L) ^ j / 2 ^ m) ^ 2 = (L ^ 2) ^ j * (1 / 4) ^ e := by
        rw [hmje, div_pow, mul_pow, pow_add]
        have h4 : ((2 : ℝ) ^ j) ^ 2 = 4 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h4' : ((2 : ℝ) ^ j * 2 ^ e) ^ 2 = 4 ^ j * 4 ^ e := by
          rw [mul_pow, h4]; congr 1; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [mul_pow, h4, h4', ← pow_mul, mul_comm j 2, pow_mul, one_div_pow]
        field_simp
      calc (L ^ m * x₀ ^ (N₀ + 1)) ^ 2 = (L ^ 2) ^ m * x₀ ^ (2 * (N₀ + 1)) := by ring
        _ ≤ (L ^ 2) ^ m * x₀ ^ e := by gcongr
        _ = (L ^ 2) ^ j * (L ^ 2 * x₀) ^ e := by rw [hmje, pow_add, mul_pow]; ring
        _ ≤ (L ^ 2) ^ j * (1 / 4) ^ e := by gcongr
        _ = ((2 * L) ^ j / 2 ^ m) ^ 2 := hrhs.symm
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmq1 : (m : ℝ) ^ (q + 1) = (m : ℝ) ^ q * m := Real.rpow_add_one (by positivity) q
  have hone : (1 : ℝ) ≤ (m : ℝ) ^ (q + 1) := Real.one_le_rpow hmR (by linarith)
  have hρm : ρ ^ m ≤ 1 / 2 ^ m := by
    rw [← one_div_pow]; exact pow_le_pow_left₀ hρ0 hρ m
  have hN₀ : (N₀ : ℝ) ≤ m / 2 := by
    have h1 : (N₀ : ℝ) ≤ ((m - k₀ : ℕ) : ℝ) / 2 := by rw [hN₀def]; exact_mod_cast Nat.cast_div_le
    have h2 : ((m - k₀ : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m k₀
    linarith
  set Lj := (2 * L) ^ j with hLj
  have hLj0 : 0 ≤ Lj := by positivity
  have hA : c * (1 - x₀)⁻¹ ≤ 4 / 3 * C₀ * Lj * (1 / 2 ^ m) := by
    have h1x : (1 - x₀)⁻¹ ≤ 4 / 3 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) (by linarith : (3 : ℝ) / 4 ≤ 1 - x₀)
      norm_num at this ⊢; linarith
    calc c * (1 - x₀)⁻¹ = C₀ * (L ^ m * x₀ ^ (N₀ + 1)) * (1 - x₀)⁻¹ := by rw [hc]; ring
      _ ≤ C₀ * (Lj / 2 ^ m) * (4 / 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left htailc hC₀) h1x
            (inv_nonneg.mpr (by linarith)) (by positivity)
      _ = 4 / 3 * C₀ * Lj * (1 / 2 ^ m) := by ring
  have hB : (N₀ : ℝ) * K ≤ C₁ / 2 * (m : ℝ) ^ (q + 1) * (1 / 2 ^ m) := by
    calc (N₀ : ℝ) * K ≤ (m / 2) * (C₁ * (m : ℝ) ^ q * (1 / 2 ^ m)) := by
          rw [hK]; gcongr
      _ = C₁ / 2 * (m : ℝ) ^ (q + 1) * (1 / 2 ^ m) := by rw [hmq1]; ring
  have h3 : 4 / 3 * C₀ * Lj * (1 / 2 ^ m)
      ≤ 4 / 3 * C₀ * Lj * ((m : ℝ) ^ (q + 1) * (1 / 2 ^ m)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_mul_of_one_le_left (by positivity) hone
  calc ‖E‖ ≤ c * (1 - x₀)⁻¹ + ∑ i ∈ Finset.range (N₀ + 1), g i := hE
    _ ≤ 4 / 3 * C₀ * Lj * ((m : ℝ) ^ (q + 1) * (1 / 2 ^ m))
          + C₁ / 2 * (m : ℝ) ^ (q + 1) * (1 / 2 ^ m) := by rw [hfin]; linarith
    _ = (4 / 3 * C₀ * (2 * L) ^ (k₀ - 1) + C₁ / 2) * (m : ℝ) ^ (q + 1) / 2 ^ m := by
        rw [hLj]; ring

end Assembly

/-! ## The telescoped exponential rate -/

section Rate

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]

/-- `(m+1) m^p ≤ K 2^m` for a constant `K = K(p)`. -/
lemma exists_succ_mul_rpow_le_two_pow {p : ℝ} (hp : 0 ≤ p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, ((m : ℝ) + 1) * (m : ℝ) ^ p ≤ K * 2 ^ m := by
  obtain ⟨K, hK0, hK⟩ := exists_rpow_le_two_pow hp
  refine ⟨K, hK0, fun m => le_trans ?_ (hK m)⟩
  have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h3 : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-- A defect `≤ C m^p 2^{−m}`, `m = ⌊κ/τ⌋`, is `≤ C K τ / κ` (since `κ/τ < m + 1`). -/
lemma defect_le_linear {κ τ C p K δ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hK : ∀ m : ℕ, ((m : ℝ) + 1) * (m : ℝ) ^ p ≤ K * 2 ^ m)
    (hδ : δ ≤ C * (depthLin κ τ : ℝ) ^ p / 2 ^ depthLin κ τ) : δ ≤ C * K * τ / κ := by
  set m := depthLin κ τ
  have h1 : κ < τ * ((m : ℝ) + 1) := lt_depthLin_add_one hτ
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  calc δ ≤ C * (m : ℝ) ^ p / 2 ^ m := hδ
    _ ≤ C * (m : ℝ) ^ p / 2 ^ m * (τ * ((m : ℝ) + 1) / κ) :=
        le_mul_of_one_le_right (by positivity) (by rw [le_div_iff₀ hκ]; linarith)
    _ = C * τ / κ * ((((m : ℝ) + 1) * (m : ℝ) ^ p) / 2 ^ m) := by ring
    _ ≤ C * τ / κ * K := by
        gcongr
        rw [div_le_iff₀ h2m]; exact hK m
    _ = C * K * τ / κ := by ring

/-- **Telescoped exponential rate.** Let `U` be a contraction semigroup in a normed ring and
suppose `‖S(τ) − U(τ)‖ ≤ C m^p 2^{−m}`, `m = depthLin κ τ = ⌊κ/τ⌋`, for `0 < τ ≤ κ/m₀`. Then
there is `K = K(p)` with power stability `‖S(τ)^k‖ ≤ e^{CK kτ/κ}` and
`‖S(t/n)ⁿ − U(t)‖ ≤ 2C e^{CKt/κ} · n · (κn/t)^p · 2^{−κn/t}` whenever `t/n ≤ κ/m₀`. -/
theorem exp_rate_of_defect (U S : ℝ → 𝔸) (hU0 : U 0 = 1)
    (hUadd : ∀ s s', 0 ≤ s → 0 ≤ s' → U (s + s') = U s * U s')
    (hUbd : ∀ s, 0 ≤ s → ‖U s‖ ≤ 1) {κ C p m₀ : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hm₀ : 0 < m₀)
    (hdef : ∀ τ, 0 < τ → τ ≤ κ / m₀ →
      ‖S τ - U τ‖ ≤ C * (depthLin κ τ : ℝ) ^ p / 2 ^ depthLin κ τ) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ τ, 0 < τ → τ ≤ κ / m₀ → ∀ k : ℕ, ‖S τ ^ k‖ ≤ Real.exp (C * K * (k * τ) / κ)) ∧
      ∀ t : ℝ, 0 < t → ∀ n : ℕ, 0 < n → t / n ≤ κ / m₀ →
        ‖S (t / n) ^ n - U t‖ ≤ 2 * C * Real.exp (C * K * t / κ) * n
          * (κ * n / t) ^ p * (2 : ℝ) ^ (-(κ * n / t)) := by
  obtain ⟨K, hK0, hK⟩ := exists_succ_mul_rpow_le_two_pow hp
  have hlin : ∀ τ, 0 < τ → τ ≤ κ / m₀ → ‖S τ - U τ‖ ≤ C * K * τ / κ := fun τ hτ hτκ =>
    defect_le_linear hκ hτ hC hp hK (hdef τ hτ hτκ)
  have hSa : ∀ τ, 0 < τ → ‖S τ‖ ≤ Real.exp ‖S τ - U τ‖ := by
    intro τ hτ
    have h1 : ‖S τ‖ ≤ ‖U τ‖ + ‖S τ - U τ‖ := by
      calc ‖S τ‖ = ‖U τ + (S τ - U τ)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith [hUbd τ hτ.le, Real.add_one_le_exp ‖S τ - U τ‖]
  refine ⟨K, hK0, fun τ hτ hτκ k => ?_, fun t ht n hn htn => ?_⟩
  · -- power stability
    set δ := ‖S τ - U τ‖
    calc ‖S τ ^ k‖ ≤ ‖S τ‖ ^ k := norm_pow_le _ k
      _ ≤ (Real.exp δ) ^ k := pow_le_pow_left₀ (norm_nonneg _) (hSa τ hτ) k
      _ = Real.exp (k * δ) := (Real.exp_nat_mul δ k).symm
      _ ≤ Real.exp (C * K * (k * τ) / κ) := by
          apply Real.exp_le_exp.mpr
          have h := hlin τ hτ hτκ
          have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          calc (k : ℝ) * δ ≤ k * (C * K * τ / κ) := mul_le_mul_of_nonneg_left h hk
            _ = C * K * (k * τ) / κ := by ring
  · -- the rate
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    set τ := t / n with hτdef
    have hτ : 0 < τ := div_pos ht hnR
    set x := κ * n / t with hxdef
    have hκτ : κ / τ = x := by rw [hτdef, hxdef]; field_simp
    set m := depthLin κ τ with hmdef
    have hx0 : 0 ≤ x := by positivity
    have hmx : (m : ℝ) ≤ x := by rw [← hκτ]; exact Nat.floor_le (by positivity)
    have hxm : x < m + 1 := by rw [← hκτ]; exact Nat.lt_floor_add_one _
    set δ := ‖S τ - U τ‖ with hδdef
    have hδ : δ ≤ C * (m : ℝ) ^ p / 2 ^ m := hdef τ hτ htn
    have hδ0 : 0 ≤ δ := norm_nonneg _
    have hnδ : (n : ℝ) * δ ≤ C * K * t / κ := by
      calc (n : ℝ) * δ ≤ n * (C * K * τ / κ) := mul_le_mul_of_nonneg_left (hlin τ hτ htn) hnR.le
        _ = C * K * t / κ := by rw [hτdef]; field_simp
    have hUb : ∀ j : ℕ, ‖U τ ^ j‖ ≤ Real.exp (δ * j) := by
      intro j
      rw [semigroup_pow_eq U hU0 hUadd hτ.le]
      exact (hUbd _ (by positivity)).trans (Real.one_le_exp (by positivity))
    have htel := norm_pow_sub_pow_le_exp hδ0 (hSa τ hτ) hUb n
    have hUt : U t = U τ ^ n := by
      rw [semigroup_pow_eq U hU0 hUadd hτ.le]; congr 1; rw [hτdef]; field_simp
    rw [hUt]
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

/-- **Power bound and telescoping for a bounded comparison family.** If `‖b^j‖ ≤ M` for all
`j` and `‖a − b‖ ≤ δ`, then `‖aⁿ‖ ≤ M (1 + Mδ)ⁿ` and `‖aⁿ − bⁿ‖ ≤ n M² δ (1 + Mδ)ⁿ`
(from `aⁿ − bⁿ = ∑_{i<n} aⁱ (a − b) b^{n−1−i}` and a discrete Gronwall argument). -/
lemma norm_pow_le_of_sub {a b : 𝔸} {M δ : ℝ} (hM : 0 ≤ M) (hδ : ‖a - b‖ ≤ δ)
    (hb : ∀ j : ℕ, ‖b ^ j‖ ≤ M) (n : ℕ) :
    ‖a ^ n‖ ≤ M * (1 + M * δ) ^ n ∧ ‖a ^ n - b ^ n‖ ≤ n * M ^ 2 * δ * (1 + M * δ) ^ n := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  set x := 1 + M * δ with hxdef
  have hx1 : 1 ≤ x := by rw [hxdef]; nlinarith
  have hP : ∀ j l : ℕ, ‖(a ^ j - b ^ j) * b ^ l‖ ≤ ∑ i ∈ Finset.range j, ‖a ^ i‖ * δ * M := by
    intro j
    induction j with
    | zero => intro l; simp
    | succ j ih =>
      intro l
      have hid : (a ^ (j + 1) - b ^ (j + 1)) * b ^ l
          = a ^ j * (a - b) * b ^ l + (a ^ j - b ^ j) * b ^ (l + 1) := by
        rw [pow_succ a j, pow_succ b j, pow_succ' b l]
        noncomm_ring
      rw [hid, Finset.sum_range_succ]
      have h1 : ‖a ^ j * (a - b) * b ^ l‖ ≤ ‖a ^ j‖ * δ * M := by
        calc ‖a ^ j * (a - b) * b ^ l‖ ≤ ‖a ^ j‖ * ‖a - b‖ * ‖b ^ l‖ := norm_mul₃_le
          _ ≤ ‖a ^ j‖ * δ * M := by gcongr; exact hb l
      calc ‖a ^ j * (a - b) * b ^ l + (a ^ j - b ^ j) * b ^ (l + 1)‖
          ≤ ‖a ^ j * (a - b) * b ^ l‖ + ‖(a ^ j - b ^ j) * b ^ (l + 1)‖ := norm_add_le _ _
        _ ≤ ‖a ^ j‖ * δ * M + ∑ i ∈ Finset.range j, ‖a ^ i‖ * δ * M := add_le_add h1 (ih (l + 1))
        _ = _ := by ring
  have hT : ∀ j : ℕ, ‖a ^ j - b ^ j‖ ≤ ∑ i ∈ Finset.range j, ‖a ^ i‖ * δ * M := fun j => by
    simpa using hP j 0
  have hpow : ∀ j : ℕ, ‖a ^ j‖ ≤ M * x ^ j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      have h1 : ‖a ^ j‖ ≤ M + ∑ i ∈ Finset.range j, ‖a ^ i‖ * δ * M := by
        calc ‖a ^ j‖ = ‖b ^ j + (a ^ j - b ^ j)‖ := by congr 1; abel
          _ ≤ ‖b ^ j‖ + ‖a ^ j - b ^ j‖ := norm_add_le _ _
          _ ≤ _ := add_le_add (hb j) (hT j)
      have h2 : ∑ i ∈ Finset.range j, ‖a ^ i‖ * δ * M
          ≤ ∑ i ∈ Finset.range j, M * x ^ i * δ * M :=
        Finset.sum_le_sum fun i hi => by gcongr; exact ih i (Finset.mem_range.mp hi)
      have h3 : ∑ i ∈ Finset.range j, M * x ^ i * δ * M = M * (x ^ j - 1) := by
        calc ∑ i ∈ Finset.range j, M * x ^ i * δ * M
            = M * ((∑ i ∈ Finset.range j, x ^ i) * (x - 1)) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hxdef]; ring
          _ = M * (x ^ j - 1) := by rw [geom_sum_mul]
      linarith
  refine ⟨hpow n, ?_⟩
  calc ‖a ^ n - b ^ n‖ ≤ ∑ i ∈ Finset.range n, ‖a ^ i‖ * δ * M := hT n
    _ ≤ ∑ i ∈ Finset.range n, M * x ^ n * δ * M := Finset.sum_le_sum fun i hi => by
        have hi' : i ≤ n := (Finset.mem_range.mp hi).le
        have := hpow i
        have hxi : x ^ i ≤ x ^ n := pow_le_pow_right₀ hx1 hi'
        gcongr
        exact this.trans (by gcongr)
    _ = n * M ^ 2 * δ * x ^ n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Telescoped exponential rate for a bounded semigroup** (`‖U(s)‖ ≤ M`, e.g. the `L²` case
`M = 1.003`). Under the defect hypothesis of `exp_rate_of_defect`:
`‖S(τ)^k‖ ≤ M e^{MCK kτ/κ}` and
`‖S(t/n)ⁿ − U(t)‖ ≤ 2M²C e^{MCKt/κ} · n · (κn/t)^p · 2^{−κn/t}` whenever `t/n ≤ κ/m₀`. -/
theorem exp_rate_of_defect_bdd (U S : ℝ → 𝔸) (hU0 : U 0 = 1)
    (hUadd : ∀ s s', 0 ≤ s → 0 ≤ s' → U (s + s') = U s * U s') {M : ℝ} (hM : 0 ≤ M)
    (hUbd : ∀ s, 0 ≤ s → ‖U s‖ ≤ M) {κ C p m₀ : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hm₀ : 0 < m₀)
    (hdef : ∀ τ, 0 < τ → τ ≤ κ / m₀ →
      ‖S τ - U τ‖ ≤ C * (depthLin κ τ : ℝ) ^ p / 2 ^ depthLin κ τ) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ τ, 0 < τ → τ ≤ κ / m₀ → ∀ k : ℕ,
        ‖S τ ^ k‖ ≤ M * Real.exp (M * C * K * (k * τ) / κ)) ∧
      ∀ t : ℝ, 0 < t → ∀ n : ℕ, 0 < n → t / n ≤ κ / m₀ →
        ‖S (t / n) ^ n - U t‖ ≤ 2 * M ^ 2 * C * Real.exp (M * C * K * t / κ) * n
          * (κ * n / t) ^ p * (2 : ℝ) ^ (-(κ * n / t)) := by
  obtain ⟨K, hK0, hK⟩ := exists_succ_mul_rpow_le_two_pow hp
  have hlin : ∀ τ, 0 < τ → τ ≤ κ / m₀ → ‖S τ - U τ‖ ≤ C * K * τ / κ := fun τ hτ hτκ =>
    defect_le_linear hκ hτ hC hp hK (hdef τ hτ hτκ)
  have hb : ∀ τ, 0 < τ → ∀ j : ℕ, ‖U τ ^ j‖ ≤ M := fun τ hτ j => by
    rw [semigroup_pow_eq U hU0 hUadd hτ.le]; exact hUbd _ (by positivity)
  have hexp : ∀ (y : ℝ) (k : ℕ), 0 ≤ y → (1 + y) ^ k ≤ Real.exp (k * y) := fun y k hy => by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) k
  refine ⟨K, hK0, fun τ hτ hτκ k => ?_, fun t ht n hn htn => ?_⟩
  · set δ := ‖S τ - U τ‖
    have hδ0 : 0 ≤ δ := norm_nonneg _
    obtain ⟨h1, -⟩ := norm_pow_le_of_sub hM le_rfl (hb τ hτ) k
    calc ‖S τ ^ k‖ ≤ M * (1 + M * δ) ^ k := h1
      _ ≤ M * Real.exp (k * (M * δ)) := by gcongr; exact hexp _ k (by positivity)
      _ ≤ M * Real.exp (M * C * K * (k * τ) / κ) := by
          gcongr
          have h := hlin τ hτ hτκ
          have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          calc (k : ℝ) * (M * δ) ≤ k * (M * (C * K * τ / κ)) := by gcongr
            _ = M * C * K * (k * τ) / κ := by ring
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    set τ := t / n with hτdef
    have hτ : 0 < τ := div_pos ht hnR
    set x := κ * n / t with hxdef
    have hκτ : κ / τ = x := by rw [hτdef, hxdef]; field_simp
    set m := depthLin κ τ with hmdef
    have hx0 : 0 ≤ x := by positivity
    have hmx : (m : ℝ) ≤ x := by rw [← hκτ]; exact Nat.floor_le (by positivity)
    have hxm : x < m + 1 := by rw [← hκτ]; exact Nat.lt_floor_add_one _
    set δ := ‖S τ - U τ‖ with hδdef
    have hδ : δ ≤ C * (m : ℝ) ^ p / 2 ^ m := hdef τ hτ htn
    have hδ0 : 0 ≤ δ := norm_nonneg _
    have hnδ : (n : ℝ) * (M * δ) ≤ M * C * K * t / κ := by
      calc (n : ℝ) * (M * δ) ≤ n * (M * (C * K * τ / κ)) := by
            gcongr; exact hlin τ hτ htn
        _ = M * C * K * t / κ := by rw [hτdef]; field_simp
    obtain ⟨-, htel⟩ := norm_pow_le_of_sub hM le_rfl (hb τ hτ) n
    have hUt : U t = U τ ^ n := by
      rw [semigroup_pow_eq U hU0 hUadd hτ.le]; congr 1; rw [hτdef]; field_simp
    rw [hUt]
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
    calc ‖S τ ^ n - U τ ^ n‖ ≤ n * M ^ 2 * δ * (1 + M * δ) ^ n := htel
      _ ≤ n * M ^ 2 * δ * Real.exp (M * C * K * t / κ) := by
          gcongr
          exact (hexp _ n (by positivity)).trans (Real.exp_le_exp.mpr hnδ)
      _ ≤ n * M ^ 2 * (C * (m : ℝ) ^ p * (1 / 2 ^ m)) * Real.exp (M * C * K * t / κ) := by
          gcongr; rw [mul_one_div]; exact hδ
      _ ≤ n * M ^ 2 * (C * x ^ p * (2 * (2 : ℝ) ^ (-x))) * Real.exp (M * C * K * t / κ) := by
          gcongr
      _ = 2 * M ^ 2 * C * Real.exp (M * C * K * t / κ) * n * x ^ p * (2 : ℝ) ^ (-x) := by ring

/-- **Full-interval version of `exp_rate_of_defect_bdd`.** Let `U` be a semigroup with
`‖U(s)‖ ≤ M`, let the defect bound `‖S(τ) − U(τ)‖ ≤ C m^p 2^{−m}`, `m = ⌊κ/τ⌋`, hold on the fine
steps `0 < τ ≤ κ/m₀`, and let the coarse steps be merely bounded, `‖S(τ)‖ ≤ B` for
`κ/m₀ < τ ≤ T`. Then on the whole interval `(0, T]`:
* power stability: `sup_{kτ ≤ T} ‖S(τ)^k‖ ≤ P` for one constant `P`;
* the rate `‖S(t/n)ⁿ − U(t)‖ ≤ K' · n · (κn/t)^p · 2^{−κn/t}` for **every** `n ≥ 1` and
  `t ∈ (0, T]` (the finitely many coarse `n < m₀ t/κ` are absorbed into `K'`). -/
theorem exp_rate_of_defect_full_interval (U S : ℝ → 𝔸) (hU0 : U 0 = 1)
    (hUadd : ∀ s s', 0 ≤ s → 0 ≤ s' → U (s + s') = U s * U s') {M : ℝ} (hM : 0 ≤ M)
    (hUbd : ∀ s, 0 ≤ s → ‖U s‖ ≤ M) {κ C p m₀ T B : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hm₀ : 0 < m₀) (hT : 0 < T)
    (hB : ∀ τ, κ / m₀ < τ → τ ≤ T → ‖S τ‖ ≤ B)
    (hdef : ∀ τ, 0 < τ → τ ≤ κ / m₀ →
      ‖S τ - U τ‖ ≤ C * (depthLin κ τ : ℝ) ^ p / 2 ^ depthLin κ τ) :
    ∃ P K' : ℝ, 0 ≤ P ∧ 0 ≤ K' ∧
      (∀ τ, 0 < τ → τ ≤ T → ∀ k : ℕ, (k : ℝ) * τ ≤ T → ‖S τ ^ k‖ ≤ P) ∧
      ∀ t : ℝ, 0 < t → t ≤ T → ∀ n : ℕ, 0 < n →
        ‖S (t / n) ^ n - U t‖ ≤ K' * n * (κ * n / t) ^ p * (2 : ℝ) ^ (-(κ * n / t)) := by
  obtain ⟨K, hK0, hpowfine, hratefine⟩ :=
    exp_rate_of_defect_bdd U S hU0 hUadd hM hUbd hκ hC hp hm₀ hdef
  set B' := max B 1 with hB'
  have hB'1 : 1 ≤ B' := le_max_right _ _
  set n₁ := ⌈m₀ * T / κ⌉₊ with hn₁
  set E := Real.exp (M * C * K * T / κ) with hE
  have hMCK : 0 ≤ M * C * K := by positivity
  -- a coarse step forces few factors
  have hfew : ∀ τ, κ / m₀ < τ → ∀ k : ℕ, (k : ℝ) * τ ≤ T → k ≤ n₁ := by
    intro τ hτ k hk
    have hτpos : 0 < τ := lt_trans (by positivity) hτ
    have h1 : (k : ℝ) * (κ / m₀) ≤ T := le_trans (by gcongr) hk
    have h2 : (k : ℝ) ≤ m₀ * T / κ := by
      rw [le_div_iff₀ hκ]
      have : (k : ℝ) * (κ / m₀) * m₀ = k * κ := by field_simp
      nlinarith
    exact_mod_cast h2.trans (Nat.le_ceil _)
  set P := max (M * E) (B' ^ n₁)
  refine ⟨P, max (2 * M ^ 2 * C * E) ((B' ^ n₁ + M) / ((κ / T) ^ p * (2 : ℝ) ^ (-m₀))),
    le_max_of_le_right (by positivity), le_max_of_le_left (by positivity), ?_, ?_⟩
  · intro τ hτ hτT k hk
    by_cases hfine : τ ≤ κ / m₀
    · refine (hpowfine τ hτ hfine k).trans (le_max_of_le_left ?_)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk hMCK) hκ.le)) hM
    · push Not at hfine
      refine le_max_of_le_right ?_
      calc ‖S τ ^ k‖ ≤ ‖S τ‖ ^ k := norm_pow_le _ k
        _ ≤ B' ^ k := pow_le_pow_left₀ (norm_nonneg _) ((hB τ hfine hτT).trans (le_max_left _ _)) k
        _ ≤ B' ^ n₁ := pow_le_pow_right₀ hB'1 (hfew τ hfine k hk)
  · intro t ht htT n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    set y := κ * n / t with hy
    have hy0 : 0 < y := by positivity
    have hpos : 0 < (n : ℝ) * y ^ p * (2 : ℝ) ^ (-y) := by positivity
    by_cases hfine : t / n ≤ κ / m₀
    · refine (hratefine t ht n hn hfine).trans ?_
      have : 2 * M ^ 2 * C * Real.exp (M * C * K * t / κ) ≤ 2 * M ^ 2 * C * E :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htT hMCK) hκ.le)) (by positivity)
      calc 2 * M ^ 2 * C * Real.exp (M * C * K * t / κ) * n * y ^ p * (2 : ℝ) ^ (-y)
          = 2 * M ^ 2 * C * Real.exp (M * C * K * t / κ) * (n * y ^ p * (2 : ℝ) ^ (-y)) := by ring
        _ ≤ max (2 * M ^ 2 * C * E) ((B' ^ n₁ + M) / ((κ / T) ^ p * (2 : ℝ) ^ (-m₀)))
            * (n * y ^ p * (2 : ℝ) ^ (-y)) := by
            gcongr; exact this.trans (le_max_left _ _)
        _ = _ := by ring
    · push Not at hfine
      have htn : t / n ≤ T := (div_le_self ht.le (by exact_mod_cast hn)).trans htT
      have hnn₁ : n ≤ n₁ := hfew (t / n) hfine n (by rw [mul_div_cancel₀ _ hnR.ne']; exact htT)
      have hcoarse : ‖S (t / n) ^ n - U t‖ ≤ B' ^ n₁ + M := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ (hUbd t ht.le))
        calc ‖S (t / n) ^ n‖ ≤ ‖S (t / n)‖ ^ n := norm_pow_le _ n
          _ ≤ B' ^ n := pow_le_pow_left₀ (norm_nonneg _)
              ((hB _ hfine htn).trans (le_max_left _ _)) n
          _ ≤ B' ^ n₁ := pow_le_pow_right₀ hB'1 hnn₁
      -- lower bound for the rate profile on the coarse range
      have hyκ : κ / T ≤ y := by
        rw [hy, div_le_div_iff₀ hT ht]
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have h2 : T ≤ (n : ℝ) * T := le_mul_of_one_le_left hT.le this
        have h3 := mul_le_mul_of_nonneg_left (htT.trans h2) hκ.le
        linarith
      have hym : y < m₀ := by
        rw [hy, div_lt_iff₀ ht]
        rw [div_lt_div_iff₀ hm₀ hnR] at hfine
        linarith
      have hlow : (κ / T) ^ p * (2 : ℝ) ^ (-m₀) ≤ n * y ^ p * (2 : ℝ) ^ (-y) := by
        have h1 : (κ / T) ^ p ≤ y ^ p := Real.rpow_le_rpow (by positivity) hyκ hp
        have h2 : (2 : ℝ) ^ (-m₀) ≤ (2 : ℝ) ^ (-y) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        calc (κ / T) ^ p * (2 : ℝ) ^ (-m₀) ≤ y ^ p * (2 : ℝ) ^ (-y) := by gcongr
          _ = 1 * (y ^ p * (2 : ℝ) ^ (-y)) := by ring
          _ ≤ n * (y ^ p * (2 : ℝ) ^ (-y)) := by gcongr
          _ = n * y ^ p * (2 : ℝ) ^ (-y) := by ring
      have hden : 0 < (κ / T) ^ p * (2 : ℝ) ^ (-m₀) := by positivity
      have hnum : 0 ≤ B' ^ n₁ + M := by positivity
      calc ‖S (t / n) ^ n - U t‖ ≤ B' ^ n₁ + M := hcoarse
        _ = (B' ^ n₁ + M) / ((κ / T) ^ p * (2 : ℝ) ^ (-m₀))
              * ((κ / T) ^ p * (2 : ℝ) ^ (-m₀)) := by field_simp
        _ ≤ (B' ^ n₁ + M) / ((κ / T) ^ p * (2 : ℝ) ^ (-m₀))
              * (n * y ^ p * (2 : ℝ) ^ (-y)) := by gcongr
        _ ≤ max (2 * M ^ 2 * C * E) ((B' ^ n₁ + M) / ((κ / T) ^ p * (2 : ℝ) ^ (-m₀)))
              * (n * y ^ p * (2 : ℝ) ^ (-y)) := by gcongr; exact le_max_right _ _
        _ = _ := by ring

/-- `n^k r^n` is bounded for `0 ≤ r < 1`. -/
lemma exists_pow_mul_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, (n : ℝ) ^ k * r ^ n ≤ B := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by rwa [abs_of_nonneg hr0])
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  refine ⟨max B 0, le_max_right _ _, fun n => (hB ⟨n, rfl⟩).trans (le_max_left _ _)⟩

/-- **Geometric rate for every `1 < q < 2^{κ/t}`** (the literal form of Problem 30): under the
hypotheses of `exp_rate_of_defect`, for fixed `t > 0` there are `M_q > 0` and `n₀` with
`‖S(t/n)ⁿ − U(t)‖ ≤ M_q / qⁿ` for all `n ≥ n₀`. -/
theorem exp_rate_geometric_q (U S : ℝ → 𝔸) (hU0 : U 0 = 1)
    (hUadd : ∀ s s', 0 ≤ s → 0 ≤ s' → U (s + s') = U s * U s')
    (hUbd : ∀ s, 0 ≤ s → ‖U s‖ ≤ 1) {κ C p m₀ : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hm₀ : 0 < m₀)
    (hdef : ∀ τ, 0 < τ → τ ≤ κ / m₀ →
      ‖S τ - U τ‖ ≤ C * (depthLin κ τ : ℝ) ^ p / 2 ^ depthLin κ τ)
    {t : ℝ} (ht : 0 < t) {q : ℝ} (hq1 : 1 < q) (hq : q < (2 : ℝ) ^ (κ / t)) :
    ∃ Mq : ℝ, 0 < Mq ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ‖S (t / n) ^ n - U t‖ ≤ Mq / q ^ n := by
  obtain ⟨K, hK0, -, hrate⟩ := exp_rate_of_defect U S hU0 hUadd hUbd hκ hC hp hm₀ hdef
  set a : ℝ := (2 : ℝ) ^ (-(κ / t)) with ha
  have ha0 : 0 < a := by positivity
  have haq : a * q < 1 := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (κ / t) := by positivity
    have : a * (2 : ℝ) ^ (κ / t) = 1 := by
      rw [ha, ← Real.rpow_add (by norm_num)]; simp
    nlinarith
  set k := ⌈p⌉₊ + 1 with hk
  obtain ⟨B, hB0, hB⟩ := exists_pow_mul_geom_le (by positivity : 0 ≤ a * q) haq k
  set A : ℝ := 2 * C * Real.exp (C * K * t / κ) * (κ / t) ^ p with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A * B + 1, by positivity, max 1 ⌈t * m₀ / κ⌉₊, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : 0 < n := hn1
  have htn : t / n ≤ κ / m₀ := by
    have h1 : t * m₀ / κ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
    rw [div_le_iff₀ hκ] at h1
    rw [div_le_div_iff₀ (by positivity) hm₀]
    linarith
  have hqn : 0 < q ^ n := by positivity
  refine (hrate t ht n hn0 htn).trans ?_
  rw [le_div_iff₀ hqn]
  -- rewrite the bound as `A · n · n^p · (a q)^n`
  have h1 : (κ * n / t) ^ p = (κ / t) ^ p * (n : ℝ) ^ p := by
    rw [show κ * n / t = κ / t * n by ring, Real.mul_rpow (by positivity) (by positivity)]
  have h2 : (2 : ℝ) ^ (-(κ * n / t)) = a ^ n := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have h3 : (n : ℝ) ^ p ≤ (n : ℝ) ^ ⌈p⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hnR (Nat.le_ceil p)
  have h4 : (n : ℝ) * (n : ℝ) ^ ⌈p⌉₊ = (n : ℝ) ^ k := by rw [hk, pow_succ]; ring
  calc 2 * C * Real.exp (C * K * t / κ) * n * (κ * n / t) ^ p * (2 : ℝ) ^ (-(κ * n / t)) * q ^ n
      = A * ((n : ℝ) * (n : ℝ) ^ p * (a * q) ^ n) := by rw [h1, h2, hA, mul_pow]; ring
    _ ≤ A * ((n : ℝ) ^ k * (a * q) ^ n) := by
        gcongr
        rw [← h4]; gcongr
    _ ≤ A * B := by gcongr; exact hB n
    _ ≤ A * B + 1 := by linarith

/-- **Geometric rate on modules**: with the hypotheses of `exp_rate_geometric_q`, on every
normed `𝔸`-module `E`, `‖(S(t/n)ⁿ − U(t)) f‖ ≤ M_q ‖f‖ / qⁿ` for all `n ≥ n₀` and `f ∈ E`. -/
theorem exp_rate_geometric_q_smul {E : Type*} [NormedAddCommGroup E] [Module 𝔸 E]
    [IsBoundedSMul 𝔸 E] (U S : ℝ → 𝔸) (hU0 : U 0 = 1)
    (hUadd : ∀ s s', 0 ≤ s → 0 ≤ s' → U (s + s') = U s * U s')
    (hUbd : ∀ s, 0 ≤ s → ‖U s‖ ≤ 1) {κ C p m₀ : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hm₀ : 0 < m₀)
    (hdef : ∀ τ, 0 < τ → τ ≤ κ / m₀ →
      ‖S τ - U τ‖ ≤ C * (depthLin κ τ : ℝ) ^ p / 2 ^ depthLin κ τ)
    {t : ℝ} (ht : 0 < t) {q : ℝ} (hq1 : 1 < q) (hq : q < (2 : ℝ) ^ (κ / t)) :
    ∃ Mq : ℝ, 0 < Mq ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ f : E,
      ‖(S (t / n) ^ n - U t) • f‖ ≤ Mq * ‖f‖ / q ^ n := by
  obtain ⟨Mq, hMq, n₀, h⟩ :=
    exp_rate_geometric_q U S hU0 hUadd hUbd hκ hC hp hm₀ hdef ht hq1 hq
  refine ⟨Mq, hMq, n₀, fun n hn f => ?_⟩
  calc ‖(S (t / n) ^ n - U t) • f‖ ≤ ‖S (t / n) ^ n - U t‖ * ‖f‖ := norm_smul_le _ _
    _ ≤ Mq / q ^ n * ‖f‖ := mul_le_mul_of_nonneg_right (h n hn) (norm_nonneg f)
    _ = Mq * ‖f‖ / q ^ n := by ring

/-- **Assembly at exponential depth.** If for every `0 < τ ≤ κ/m₀` (`m₀ ≥ 1`) the one-step error
has a Dyson expansion obeying the half-depth tail/branch bounds of `one_step_assembly_exp` at
depth `m = depthLin κ τ` with uniform constants, then
`‖S(t/n)ⁿ − U(t)‖ ≤ 2C e^{CKt/κ} n (κn/t)^{q+1} 2^{−κn/t}`, `C = 4C₀/3 + C₁/2`. -/
theorem exp_rate_of_branch_bounds [NormedAlgebra ℝ 𝔸] (U S : ℝ → 𝔸) (hU0 : U 0 = 1)
    (hUadd : ∀ s s', 0 ≤ s → 0 ≤ s' → U (s + s') = U s * U s')
    (hUbd : ∀ s, 0 ≤ s → ‖U s‖ ≤ 1) {κ m₀ q ε C₀ C₁ L x₀ ρ : ℝ} (hκ : 0 < κ) (hm₀ : 1 ≤ m₀)
    (hq : 0 ≤ q) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hL : 1 ≤ L) (hx₀ : 0 ≤ x₀)
    (hLx : L ^ 2 * x₀ ≤ 1 / 4) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2)
    (hbranch : ∀ τ, 0 < τ → τ ≤ κ / m₀ → ∃ D : ℕ → 𝔸,
      HasSum (fun N => ε ^ N • D N) (S τ - U τ) ∧ D 0 = 0 ∧
      (∀ N, 1 ≤ N → N ≤ depthLin κ τ / 2 →
        |ε| ^ N * ‖D N‖ ≤ C₁ * (depthLin κ τ : ℝ) ^ q * ρ ^ depthLin κ τ) ∧
      (∀ N, depthLin κ τ / 2 < N → |ε| ^ N * ‖D N‖ ≤ C₀ * L ^ depthLin κ τ * x₀ ^ N)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → ∀ n : ℕ, 0 < n → t / n ≤ κ / m₀ →
      ‖S (t / n) ^ n - U t‖ ≤ 2 * (4 / 3 * C₀ + C₁ / 2)
        * Real.exp ((4 / 3 * C₀ + C₁ / 2) * K * t / κ) * n
        * (κ * n / t) ^ (q + 1) * (2 : ℝ) ^ (-(κ * n / t)) := by
  have hdef : ∀ τ, 0 < τ → τ ≤ κ / m₀ →
      ‖S τ - U τ‖ ≤ (4 / 3 * C₀ + C₁ / 2) * (depthLin κ τ : ℝ) ^ (q + 1) / 2 ^ depthLin κ τ := by
    intro τ hτ hτκ
    obtain ⟨D, hD, hD0, hlow, htail⟩ := hbranch τ hτ hτκ
    have hτκ' : τ ≤ κ := hτκ.trans (div_le_self hκ.le hm₀)
    exact one_step_assembly_exp (V := 𝔸) (depthLin κ τ) (one_le_depthLin hτ hτκ') hq hC₀ hC₁
      hL hx₀ hLx hρ0 hρ D (S τ - U τ) hD hD0 hlow htail
  obtain ⟨K, hK0, -, hrate⟩ := exp_rate_of_defect U S hU0 hUadd hUbd hκ (by positivity)
    (by linarith) (by linarith) hdef
  exact ⟨K, hK0, hrate⟩

end Rate

end RemizovProblem30ExpLayer
