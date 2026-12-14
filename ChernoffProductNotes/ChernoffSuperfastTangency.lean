import Mathlib
import ChernoffProductNotes.ChernoffExactRateOrderK

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false

/-!
# Superfast Chernoff products and exact leading terms of Richardson extrapolation

Two refinements around Remizov's Problem 30 (superfast Chernoff approximations), bounded case.
Neither statement is a solution of Problem 30 as formally stated (there: `UC_b(ℝ)`, an
unbounded generator, a dense subspace, one Chernoff function `S`, arbitrary `UC_b`
coefficients).

## Part A: superfast convergence forces infinite tangency (bounded generator)

Let `𝔸` be a complete normed `ℝ`-algebra, `L ∈ 𝔸`, and let `F : ℝ → 𝔸` have Taylor coefficients
`a_i` at `0` (`F τ = ∑_{i ≤ k} τ^i a_i + O(τ^{k+1})` as `τ → 0⁺`, for each `k`) with `a_0 = 1`,
`a_1 = L`, and bounded powers `‖F τ^i‖ ≤ C₀` for `0 < τ ≤ δ₀`.

* `superfast_at_time_taylor_coeff_eq`: there is `t₀ = t₀(L) > 0` such that if for a single
  `t ∈ (0, t₀)`, `t ≤ δ₀`, `‖F(t/n)^n − e^{tL}‖ = O(n^{−k})` for every `k`, then `a_i = L^i/i!`
  for all `i`;
* `superfast_taylor_coeff_eq`: the same if superfast convergence holds for all `t ∈ (0, ε)`;
* `superfast_iteratedDeriv_eq`: for analytic `F`, `F^{(j)}(0) = L^j` for all `j`;
* `exact_rate_of_first_wrong_coeff` (contrapositive): if `a_{k+1}` is the first wrong coefficient,
  then for all small `t` the error is `≍ n^{−k}` with leading coefficient
  `B_k(t) = t^k ∫₀ᵗ e^{(t−s)L} E e^{sL} ds ≠ 0`, `E = a_{k+1} − L^{k+1}/(k+1)!`;
* `quaternion_exact_rate_fails_at_pi`: the small-time restriction cannot be dropped from the
  exact-rate statement (`B_k(π) = 0` for `F τ = e^{τi} + τ^{k+1} j`).

The proof reduces to the order-`k` exact rate of `ChernoffExactRateOrderK`.

## Part B: exact leading term of `m`-node Richardson extrapolation

Let `P N = T + ∑_{r=1}^{m} N^{−pr} E_r + O(N^{−μ})` in a normed space, `j_ℓ` distinct positive
nodes, and `c_ℓ` the Lagrange weights at `0` in the variable `x = n^{−p}`
(`richardsonWeight`). Then (`richardson_exact_leading_term`, `richardson_exact_rate`)

  `∑ c_ℓ P(j_ℓ n) = T + γ_m n^{−pm} E_m + O(n^{−μ})`,   `γ_m = (−1)^{m−1} ∏ j_ℓ^{−p} ≠ 0`,

so the fixed-depth rate `n^{−pm}` is attained iff `E_m ≠ 0`, and rates faster than every power
need growing depth. The abstract version under moment conditions on the weights
(general exponents `ν_r`) is `richardson_leading_term_of_moments`.
For the nodes `1, …, m` and `p = 2` the Lagrange weights are Koudjinan's weights
`c_ℓ = (−1)^{m−ℓ} 2 ℓ^{2m} / ((m−ℓ)! (m+ℓ)!)` (`richardsonWeight_Icc_eq_koudjinanWeight`) and
`γ_m = (−1)^{m−1}/(m!)²` (`koudjinan_exact_leading_term`, `koudjinan_exact_rate`).

## Part C: a multiproduct is not one Chernoff product

`heat_two_node_multiproduct_not_chernoff_power`: for the heat symbol, the two-node combination
`−(1/3) u₁^n + (4/3) u₂^n` is not of the form `S^n` for any `S` independent of `n`.

References: Remizov, Problem 30 in arXiv:2410.00416; Koudjinan, arXiv:2610.16094.
-/

open Filter Topology Finset NormedSpace Asymptotics
open ChernoffProductNotes.InverseChernoffDuhamel ChernoffProductNotes.ChernoffExactRate

namespace ChernoffProductNotes.ChernoffSuperfastTangency

/-! ## Part A. Superfast convergence of a single Chernoff product forces infinite tangency -/

section Tangency

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- `F τ = ∑_{i ≤ k} τ^i a_i + O(τ^{k+1})` as `τ → 0⁺`, for every `k` (an asymptotic power
series at `0`; e.g. the Taylor series of an analytic or `C^∞` function). -/
def HasTaylorCoeffsAtZero (F : ℝ → 𝔸) (a : ℕ → 𝔸) : Prop :=
  ∀ k : ℕ, (fun τ : ℝ => F τ - ∑ i ∈ range (k + 1), τ ^ i • a i) =O[𝓝[>] (0 : ℝ)]
    fun τ => τ ^ (k + 1)

/-- The Chernoff powers converge faster than every power of `1/n` at the time `t`:
`‖F(t/n)^n − e^{tL}‖ = O(n^{−k})` for every `k`. -/
def IsSuperfastAt (F : ℝ → 𝔸) (L : 𝔸) (t : ℝ) : Prop :=
  ∀ k : ℕ, (fun n : ℕ => chernoffPower F t n - exp (t • L)) =O[atTop]
    fun n : ℕ => ((n : ℝ) ^ k)⁻¹

/-- Taylor remainder of `τ ↦ e^{τL}`: `e^{τL} − ∑_{i ≤ k} τ^i L^i/i! = O(τ^{k+1})` as `τ → 0`. -/
theorem exp_smul_taylor (L : 𝔸) (k : ℕ) :
    (fun τ : ℝ => exp (τ • L) - ∑ i ∈ range (k + 1), τ ^ i • ((i.factorial : ℝ)⁻¹ • L ^ i))
      =O[𝓝 (0 : ℝ)] fun τ => τ ^ (k + 1) := by
  have h := (exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := 𝔸)).isBigO_sub_partialSum_pow (k + 1)
  have ht : Tendsto (fun τ : ℝ => τ • L) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun τ : ℝ => τ • L) := continuous_id.smul continuous_const
    simpa using this.tendsto 0
  have h2 := h.comp_tendsto ht
  have heq : ((fun y : 𝔸 => exp (0 + y) - (expSeries ℝ 𝔸).partialSum (k + 1) y) ∘
      fun τ : ℝ => τ • L) = fun τ : ℝ =>
        exp (τ • L) - ∑ i ∈ range (k + 1), τ ^ i • ((i.factorial : ℝ)⁻¹ • L ^ i) := by
    funext τ
    simp only [Function.comp, zero_add, FormalMultilinearSeries.partialSum, expSeries_apply_eq,
      smul_pow]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm]
  rw [heq] at h2
  refine h2.trans (IsBigO.of_bound (‖L‖ ^ (k + 1)) (Eventually.of_forall fun τ => ?_))
  simp only [Function.comp, norm_pow, norm_smul]
  rw [norm_mul, norm_norm, norm_norm, mul_pow, mul_comm]

/-- An `O(τ^q)` bound as `τ → 0⁺` gives an explicit bound `K τ^q` on some `(0, δ]`. -/
lemma bound_of_isBigO_nhdsGT {f : ℝ → 𝔸} {q : ℕ}
    (h : f =O[𝓝[>] (0 : ℝ)] fun τ => τ ^ q) :
    ∃ K δ : ℝ, 0 < δ ∧ ∀ τ, 0 < τ → τ ≤ δ → ‖f τ‖ ≤ K * τ ^ q := by
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hc
  refine ⟨c, u, hu, fun τ hτ hτu => ?_⟩
  have := hsub ⟨hτ, hτu⟩
  simp only [Set.mem_setOf_eq, norm_pow, Real.norm_of_nonneg hτ.le] at this
  exact this

/-- If the first `j₀` Taylor coefficients of `F` agree with those of `e^{τL}`, then `F` is tangent
to `e^{τL}` of order `j₀ − 1` with defect `E = a_{j₀} − L^{j₀}/j₀!`:
`F τ − e^{τL} − τ^{j₀} E = O(τ^{j₀+1})`. -/
theorem tangency_of_taylor_coeffs {F : ℝ → 𝔸} {a : ℕ → 𝔸} (L : 𝔸)
    (hT : HasTaylorCoeffsAtZero F a) {j₀ : ℕ}
    (hbelow : ∀ i < j₀, a i = (i.factorial : ℝ)⁻¹ • L ^ i) :
    (fun τ : ℝ => F τ - exp (τ • L) - τ ^ j₀ • (a j₀ - (j₀.factorial : ℝ)⁻¹ • L ^ j₀))
      =O[𝓝[>] (0 : ℝ)] fun τ => τ ^ (j₀ + 1) := by
  have h := (hT j₀).sub ((exp_smul_taylor L j₀).mono nhdsWithin_le_nhds)
  refine h.congr_left fun τ => ?_
  have hsum : ∑ i ∈ range (j₀ + 1), τ ^ i • a i
      = ∑ i ∈ range (j₀ + 1), τ ^ i • ((i.factorial : ℝ)⁻¹ • L ^ i)
        + τ ^ j₀ • (a j₀ - (j₀.factorial : ℝ)⁻¹ • L ^ j₀) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_congr rfl
      fun i hi => by rw [hbelow i (Finset.mem_range.mp hi)], smul_sub]
    abel
  rw [hsum]; abel

/-- **Nondegeneracy time depending only on `L`.** There is `t₀ > 0` such that `B_k(t) ≠ 0` for
every `E ≠ 0`, every `k` and every `0 < t < t₀` (the proof of `exists_exactBias_ne_zero` with
`E` quantified inside). -/
theorem exists_time_exactBias_ne_zero_uniform (L : 𝔸) :
    ∃ t₀ > 0, ∀ E : 𝔸, E ≠ 0 → ∀ k : ℕ, ∀ t, 0 < t → t < t₀ → exactBias k L E t ≠ 0 := by
  set c := (expBound L 1 + 1) * lipBound L 1 with hc
  have hc0 : 0 ≤ c := by
    have := expBound_nonneg L zero_le_one
    have := lipBound_nonneg L zero_le_one
    positivity
  refine ⟨min 1 (1 / (c + 1)), by positivity, fun E hE k t ht htt => ?_⟩
  have ht1 : t ≤ 1 := (htt.trans_le (min_le_left _ _)).le
  have ht2 : t < 1 / (c + 1) := htt.trans_le (min_le_right _ _)
  apply exactBias_ne_zero_of_small k L E hE ht
  have hΓ := expBound_mono L ht.le ht1
  have hΛ := lipBound_mono L ht.le ht1
  have hΛ0 := lipBound_nonneg L ht.le
  have hΓ1 := expBound_nonneg L zero_le_one
  have h1 : (expBound L t + 1) * lipBound L t ≤ c := by
    rw [hc]; exact mul_le_mul (by linarith) hΛ hΛ0 (by linarith)
  calc (expBound L t + 1) * lipBound L t * t ≤ c * t := by gcongr
    _ ≤ c * (1 / (c + 1)) := by gcongr
    _ < 1 := by rw [mul_one_div, div_lt_one (by linarith)]; linarith

/-- **Order-`k` tangency with a nonzero leading coefficient excludes superfast convergence.**
If `‖F τ − e^{τL} − τ^{k+1}E‖ ≤ Kτ^{k+2}` on `(0, δ]`, the powers are stable and
`B_k(t) ≠ 0`, then `n^k ‖F(t/n)^n − e^{tL}‖ → ‖B_k(t)‖ > 0`, so the convergence at `t` is not
`O(n^{−k−1})`. -/
theorem not_superfast_of_tangency (F : ℝ → 𝔸) (L E : 𝔸) {k : ℕ} (hk : 1 ≤ k)
    {K δ C₀ t : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hF : ∀ τ, 0 < τ → τ ≤ δ → ‖F τ - exp (τ • L) - τ ^ (k + 1) • E‖ ≤ K * τ ^ (k + 2))
    (hstab : ∀ n : ℕ, 0 < n → ∀ j < n, ‖F (t / n) ^ j‖ ≤ C₀)
    (hB : exactBias k L E t ≠ 0) : ¬ IsSuperfastAt F L t := by
  intro hsf
  obtain ⟨-, h2, -, -, -⟩ := chernoff_exact_rate F L E hk ht hδ hF hstab hB
  obtain ⟨c, hc⟩ := (hsf (k + 1)).bound
  have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ k * ‖chernoffPower F t n - exp (t • L)‖) atTop
      (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
      (tendsto_const_div_atTop_nhds_zero_nat c)
    filter_upwards [hc, eventually_gt_atTop 0] with n hn hn0
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [norm_inv, norm_pow, Real.norm_of_nonneg hnR.le] at hn
    calc (n : ℝ) ^ k * ‖chernoffPower F t n - exp (t • L)‖
        ≤ (n : ℝ) ^ k * (c * ((n : ℝ) ^ (k + 1))⁻¹) := by gcongr
      _ = c / n := by rw [pow_succ]; field_simp
  exact hB (norm_eq_zero.mp (tendsto_nhds_unique h2 h0))


/-- `1 = L^0/0!`. -/
lemma coeff_zero_eq (L : 𝔸) : (1 : 𝔸) = ((0 : ℕ).factorial : ℝ)⁻¹ • L ^ 0 := by simp

/-- `L = L^1/1!`. -/
lemma coeff_one_eq (L : 𝔸) : L = ((1 : ℕ).factorial : ℝ)⁻¹ • L ^ 1 := by simp

/-- **Superfast convergence at one small time forces infinite tangency (bounded case).**
There is `t₀ > 0` depending only on `L` with the following property. Let `F` have Taylor
coefficients `a_i` at `0` with `a_0 = 1`, `a_1 = L`, and let `‖F τ^i‖ ≤ C₀` for
`0 < τ ≤ δ₀`. If for a single time `0 < t < t₀`, `t ≤ δ₀`, the Chernoff powers satisfy
`‖F(t/n)^n − e^{tL}‖ = O(n^{−k})` for every `k`, then `a_i = L^i/i!` for every `i`.

The smallness of `t` is needed for the argument: for the quaternion example
`F τ = e^{τi} + τ^{k+1} j` the leading coefficient vanishes at `t = π`
(`quaternion_exact_rate_fails_at_pi`). -/
theorem superfast_at_time_taylor_coeff_eq (L : 𝔸) :
    ∃ t₀ > 0, ∀ (F : ℝ → 𝔸) (a : ℕ → 𝔸) (δ₀ C₀ : ℝ), HasTaylorCoeffsAtZero F a →
      a 0 = 1 → a 1 = L → (∀ τ, 0 < τ → τ ≤ δ₀ → ∀ i : ℕ, ‖F τ ^ i‖ ≤ C₀) →
      ∀ t, 0 < t → t < t₀ → t ≤ δ₀ → IsSuperfastAt F L t →
      ∀ i : ℕ, a i = (i.factorial : ℝ)⁻¹ • L ^ i := by
  obtain ⟨t₀, ht₀, hne⟩ := exists_time_exactBias_ne_zero_uniform L
  refine ⟨t₀, ht₀, fun F a δ₀ C₀ hT h0 h1 hpow t ht htt htδ hsf => ?_⟩
  by_contra hbad
  push Not at hbad
  classical
  let j₀ := Nat.find hbad
  have hj₀ : a j₀ ≠ (j₀.factorial : ℝ)⁻¹ • L ^ j₀ := Nat.find_spec hbad
  have hbelow : ∀ i < j₀, a i = (i.factorial : ℝ)⁻¹ • L ^ i := fun i hi => by
    by_contra h; exact Nat.find_min hbad hi h
  have hj₀2 : 2 ≤ j₀ := by
    by_contra h
    interval_cases hj : j₀
    · exact hj₀ (h0.trans (coeff_zero_eq L))
    · exact hj₀ (h1.trans (coeff_one_eq L))
  obtain ⟨k, hk⟩ : ∃ k, j₀ = k + 1 := ⟨j₀ - 1, by omega⟩
  rw [hk] at hj₀ hbelow
  set E := a (k + 1) - ((k + 1).factorial : ℝ)⁻¹ • L ^ (k + 1) with hE
  have hE0 : E ≠ 0 := sub_ne_zero.mpr hj₀
  obtain ⟨K, δ, hδ, hK⟩ := bound_of_isBigO_nhdsGT (tangency_of_taylor_coeffs L hT hbelow)
  have hF : ∀ τ, 0 < τ → τ ≤ δ → ‖F τ - exp (τ • L) - τ ^ (k + 1) • E‖ ≤ K * τ ^ (k + 2) :=
    fun τ hτ hτδ => (hK τ hτ hτδ).trans_eq (by ring)
  have hstab : ∀ n : ℕ, 0 < n → ∀ j < n, ‖F (t / n) ^ j‖ ≤ C₀ := by
    intro n hn j _
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact hpow _ (div_pos ht (by linarith)) ((div_le_self ht.le hnR).trans htδ) j
  exact not_superfast_of_tangency F L E (by omega) ht hδ hF hstab (hne E hE0 k t ht htt) hsf

/-- **Superfast convergence for all small times forces infinite tangency.** If the Chernoff
powers converge faster than every power of `1/n` for all `t ∈ (0, ε)`, then `a_i = L^i/i!`
for every `i`. -/
theorem superfast_taylor_coeff_eq (F : ℝ → 𝔸) (a : ℕ → 𝔸) (L : 𝔸) {δ₀ C₀ ε : ℝ}
    (hT : HasTaylorCoeffsAtZero F a) (h0 : a 0 = 1) (h1 : a 1 = L) (hδ₀ : 0 < δ₀)
    (hpow : ∀ τ, 0 < τ → τ ≤ δ₀ → ∀ i : ℕ, ‖F τ ^ i‖ ≤ C₀) (hε : 0 < ε)
    (hsf : ∀ t, 0 < t → t < ε → IsSuperfastAt F L t) :
    ∀ i : ℕ, a i = (i.factorial : ℝ)⁻¹ • L ^ i := by
  obtain ⟨t₀, ht₀, h⟩ := superfast_at_time_taylor_coeff_eq L
  set t := min (min t₀ ε) δ₀ / 2 with ht
  have hm : 0 < min (min t₀ ε) δ₀ := lt_min (lt_min ht₀ hε) hδ₀
  have htpos : 0 < t := by positivity
  have htm : t < min (min t₀ ε) δ₀ := by linarith
  exact h F a δ₀ C₀ hT h0 h1 hpow t htpos
    (htm.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    (htm.le.trans (min_le_right _ _))
    (hsf t htpos (htm.trans_le ((min_le_left _ _).trans (min_le_right _ _))))

/-- **Contrapositive with the exact rate.** If `a_{k+1}` is the first Taylor coefficient that
differs from `L^{k+1}/(k+1)!`, then `k ≥ 1` and for all small `t` the leading coefficient
`B_k(t)` of `E = a_{k+1} − L^{k+1}/(k+1)!` is nonzero, `n^k ‖F(t/n)^n − e^{tL}‖ → ‖B_k(t)‖`,
and the convergence at `t` is not superfast. -/
theorem exact_rate_of_first_wrong_coeff (F : ℝ → 𝔸) (a : ℕ → 𝔸) (L : 𝔸) {δ₀ C₀ : ℝ}
    (hT : HasTaylorCoeffsAtZero F a) (h1 : a 1 = L)
    (hpow : ∀ τ, 0 < τ → τ ≤ δ₀ → ∀ i : ℕ, ‖F τ ^ i‖ ≤ C₀) {k : ℕ}
    (hbelow : ∀ i < k + 1, a i = (i.factorial : ℝ)⁻¹ • L ^ i)
    (hwrong : a (k + 1) ≠ ((k + 1).factorial : ℝ)⁻¹ • L ^ (k + 1)) :
    1 ≤ k ∧ ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → t ≤ δ₀ →
      exactBias k L (a (k + 1) - ((k + 1).factorial : ℝ)⁻¹ • L ^ (k + 1)) t ≠ 0 ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ k * ‖chernoffPower F t n - exp (t • L)‖) atTop
        (𝓝 ‖exactBias k L (a (k + 1) - ((k + 1).factorial : ℝ)⁻¹ • L ^ (k + 1)) t‖) ∧
      ¬ IsSuperfastAt F L t := by
  have hk : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst hk0
    exact hwrong (h1.trans (coeff_one_eq L))
  refine ⟨hk, ?_⟩
  set E := a (k + 1) - ((k + 1).factorial : ℝ)⁻¹ • L ^ (k + 1) with hE
  have hE0 : E ≠ 0 := sub_ne_zero.mpr hwrong
  obtain ⟨t₀, ht₀, hne⟩ := exists_exactBias_ne_zero L E hE0
  obtain ⟨K, δ, hδ, hK⟩ := bound_of_isBigO_nhdsGT (tangency_of_taylor_coeffs L hT hbelow)
  refine ⟨t₀, ht₀, fun t ht htt htδ => ?_⟩
  have hstab : ∀ n : ℕ, 0 < n → ∀ j < n, ‖F (t / n) ^ j‖ ≤ C₀ := by
    intro n hn j _
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact hpow _ (div_pos ht (by linarith)) ((div_le_self ht.le hnR).trans htδ) j
  have hB := hne k t ht htt
  have hF : ∀ τ, 0 < τ → τ ≤ δ → ‖F τ - exp (τ • L) - τ ^ (k + 1) • E‖ ≤ K * τ ^ (k + 2) :=
    fun τ hτ hτδ => (hK τ hτ hτδ).trans_eq (by ring)
  obtain ⟨-, h2, -⟩ := chernoff_exact_rate F L E hk ht hδ hF hstab hB
  exact ⟨hB, h2, not_superfast_of_tangency F L E hk ht hδ hF hstab hB⟩

/-- An analytic `F` (power series `p` at `0`) has the Taylor coefficients `p.coeff i`. -/
theorem hasTaylorCoeffsAtZero_of_hasFPowerSeriesAt {F : ℝ → 𝔸}
    {p : FormalMultilinearSeries ℝ ℝ 𝔸} (hF : HasFPowerSeriesAt F p 0) :
    HasTaylorCoeffsAtZero F p.coeff := by
  intro k
  have h := (hF.isBigO_sub_partialSum_pow (k + 1)).mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h' : (fun τ : ℝ => ‖τ‖ ^ (k + 1)) =O[𝓝[>] (0 : ℝ)] fun τ => τ ^ (k + 1) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun τ => by simp)
  refine (h.trans h').congr_left fun τ => ?_
  simp only [zero_add, FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff]

/-- For analytic `F`, `p.coeff n = F^{(n)}(0)/n!`. -/
theorem hasFPowerSeriesAt_coeff_eq_iteratedDeriv {F : ℝ → 𝔸}
    {p : FormalMultilinearSeries ℝ ℝ 𝔸} (hF : HasFPowerSeriesAt F p 0) (n : ℕ) :
    p.coeff n = (n.factorial : ℝ)⁻¹ • iteratedDeriv n F 0 := by
  obtain ⟨r, hr⟩ := hF
  have h := hr.factorial_smul 1 n
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    one_pow, one_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_smul]

/-- **Analytic version: `F^{(j)}(0) = L^j`.** If `F` is analytic at `0`, `F 0 = 1`,
`F'(0) = L`, the powers of `F τ` are bounded for small `τ`, and the Chernoff powers converge
faster than every power of `1/n` for all small `t`, then `F^{(j)}(0) = L^j` for all `j`. -/
theorem superfast_iteratedDeriv_eq (F : ℝ → 𝔸) (L : 𝔸) {p : FormalMultilinearSeries ℝ ℝ 𝔸}
    {δ₀ C₀ ε : ℝ} (hF : HasFPowerSeriesAt F p 0) (h0 : F 0 = 1) (h1 : deriv F 0 = L)
    (hδ₀ : 0 < δ₀) (hpow : ∀ τ, 0 < τ → τ ≤ δ₀ → ∀ i : ℕ, ‖F τ ^ i‖ ≤ C₀) (hε : 0 < ε)
    (hsf : ∀ t, 0 < t → t < ε → IsSuperfastAt F L t) :
    ∀ i : ℕ, iteratedDeriv i F 0 = L ^ i := by
  have hc := hasFPowerSeriesAt_coeff_eq_iteratedDeriv hF
  have h := superfast_taylor_coeff_eq F p.coeff L (hasTaylorCoeffsAtZero_of_hasFPowerSeriesAt hF)
    (by rw [hc]; simp [h0]) (by rw [hc]; simp [h1]) hδ₀ hpow hε hsf
  intro i
  have hi := (hc i).symm.trans (h i)
  have hf : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have := congrArg (fun x : 𝔸 => (i.factorial : ℝ) • x) hi
  simpa [smul_smul, mul_inv_cancel₀ hf] using this

/-- **The small-time requirement for the exact rate.** For the quaternion Chernoff function
`F τ = e^{τi} + τ^{k+1} j` (first wrong Taylor coefficient of order `k + 1`, defect `E = j ≠ 0`),
the leading coefficient `B_k(π)` vanishes and `n^k ‖F(π/n)^n − e^{πi}‖ → 0`: at `t = π` the
rate `n^{−k}` of `exact_rate_of_first_wrong_coeff` is not attained. This does not show that the
convergence at `t = π` is superfast. -/
theorem quaternion_exact_rate_fails_at_pi {k : ℕ} (hk : 1 ≤ k) :
    qJ ≠ 0 ∧ exactBias k qI qJ Real.pi = 0 ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ k *
      ‖chernoffPower (quaternionChernoff k) Real.pi n - exp (Real.pi • qI)‖) atTop (𝓝 0) := by
  obtain ⟨-, hJ, C, -, hC⟩ := quaternion_chernoff_faster_at_pi hk
  refine ⟨hJ, exactBias_quaternion_pi_eq_zero k, ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc (n : ℝ) ^ k * ‖chernoffPower (quaternionChernoff k) Real.pi n - exp (Real.pi • qI)‖
      ≤ (n : ℝ) ^ k * (C / (n : ℝ) ^ (k + 1)) := by gcongr; exact hC n hn
    _ = C / n := by rw [pow_succ]; field_simp

end Tangency

/-! ## Part B. Exact leading term of `m`-node Richardson extrapolation -/

section Weights

open Polynomial

variable {ι : Type*} [DecidableEq ι]

/-- The Lagrange weight at `0`: `c_ℓ = ℓ`-th Lagrange basis polynomial for the nodes `x` evaluated
at `0`, i.e. `c_ℓ = ∏_{i ≠ ℓ} x_i / (x_i − x_ℓ)`. -/
noncomputable def richardsonWeight (s : Finset ι) (x : ι → ℝ) (ℓ : ι) : ℝ :=
  (Lagrange.basis s x ℓ).eval 0

/-- Lagrange interpolation is exact at `0` for polynomials of degree `< #s`. -/
lemma eval_zero_interpolate (s : Finset ι) (x : ι → ℝ) (f : ℝ[X]) (hinj : Set.InjOn x s)
    (hf : f.degree < s.card) :
    f.eval 0 = ∑ ℓ ∈ s, richardsonWeight s x ℓ * f.eval (x ℓ) := by
  have h := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hinj hf)
  rw [h, Lagrange.interpolate_apply, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, richardsonWeight, mul_comm]

/-- Moment identities: `∑ c_ℓ x_ℓ^r = 0^r` for `r < #s`. -/
lemma sum_richardsonWeight_mul_pow (s : Finset ι) (x : ι → ℝ) (hinj : Set.InjOn x s)
    {r : ℕ} (hr : r < s.card) :
    ∑ ℓ ∈ s, richardsonWeight s x ℓ * x ℓ ^ r = (0 : ℝ) ^ r := by
  have h := eval_zero_interpolate s x (X ^ r) hinj (by
    rw [Polynomial.degree_X_pow]; exact_mod_cast hr)
  simpa using h.symm

/-- The first nonvanishing moment: `∑ c_ℓ x_ℓ^m = (−1)^{m−1} ∏ x_ℓ` for `m = #s ≥ 1`. -/
lemma sum_richardsonWeight_mul_pow_card (s : Finset ι) (x : ι → ℝ) (hinj : Set.InjOn x s)
    (hs : s.Nonempty) :
    ∑ ℓ ∈ s, richardsonWeight s x ℓ * x ℓ ^ s.card
      = (-1) ^ (s.card - 1) * ∏ ℓ ∈ s, x ℓ := by
  have hcard : 0 < s.card := hs.card_pos
  set f : ℝ[X] := X ^ s.card - Lagrange.nodal s x with hf
  have hdeg : f.degree < s.card := by
    have h1 : (X ^ s.card : ℝ[X]).degree = (Lagrange.nodal s x).degree := by
      rw [Polynomial.degree_X_pow, Lagrange.degree_nodal]
    have h2 := Polynomial.degree_sub_lt_left h1 (pow_ne_zero _ Polynomial.X_ne_zero)
      (by rw [(Polynomial.monic_X_pow _).leadingCoeff, (Lagrange.nodal_monic).leadingCoeff])
    rwa [Polynomial.degree_X_pow] at h2
  have h := eval_zero_interpolate s x f hinj hdeg
  have hnode : ∀ ℓ ∈ s, f.eval (x ℓ) = x ℓ ^ s.card := by
    intro ℓ hℓ
    rw [hf, Polynomial.eval_sub, Polynomial.eval_X_pow, Lagrange.eval_nodal_at_node hℓ, sub_zero]
  rw [Finset.sum_congr rfl fun ℓ hℓ => by rw [hnode ℓ hℓ]] at h
  rw [← h, hf, Polynomial.eval_sub, Polynomial.eval_X_pow, Lagrange.eval_nodal,
    zero_pow hcard.ne']
  simp only [zero_sub]
  rw [Finset.prod_neg]
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel, pow_succ]; ring

end Weights

section Abstract
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*}

/-- **Leading term of an extrapolated sequence (abstract weights).** Let
`P N = T + ∑_{r=1}^{m} N^{−ν_r} E_r + R N` with `‖R N‖ ≤ C N^{−μ}`, and let the weights satisfy
`∑ c_ℓ = 1`, `∑ c_ℓ j_ℓ^{−ν_r} = 0` for `r < m` and `= γ` for `r = m`. Then
`‖∑ c_ℓ P(j_ℓ n) − T − γ n^{−ν_m} E_m‖ ≤ (∑ |c_ℓ| j_ℓ^{−μ}) C n^{−μ}`. -/
theorem richardson_leading_term_of_moments (s : Finset ι) (j : ι → ℕ) (c : ι → ℝ)
    {m : ℕ} (hm : 1 ≤ m) (ν : ℕ → ℕ) (μ : ℕ) (γ : ℝ)
    (hsum : ∑ ℓ ∈ s, c ℓ = 1)
    (hmom : ∀ r ∈ range m,
      ∑ ℓ ∈ s, c ℓ * ((j ℓ : ℝ) ^ ν (r + 1))⁻¹ = if r + 1 = m then γ else 0)
    (P : ℕ → V) (T : V) (E : ℕ → V) {C : ℝ}
    (hP : ∀ N : ℕ, 0 < N →
      ‖P N - T - ∑ r ∈ range m, ((N : ℝ) ^ ν (r + 1))⁻¹ • E (r + 1)‖ ≤ C / (N : ℝ) ^ μ)
    (hj : ∀ ℓ ∈ s, 0 < j ℓ) {n : ℕ} (hn : 0 < n) :
    ‖∑ ℓ ∈ s, c ℓ • P (j ℓ * n) - T - (γ * ((n : ℝ) ^ ν m)⁻¹) • E m‖
      ≤ (∑ ℓ ∈ s, |c ℓ| * ((j ℓ : ℝ) ^ μ)⁻¹) * C / (n : ℝ) ^ μ := by
  set S : ℕ → V := fun N => ∑ r ∈ range m, ((N : ℝ) ^ ν (r + 1))⁻¹ • E (r + 1) with hS
  have hcomb : ∑ ℓ ∈ s, c ℓ • S (j ℓ * n) = (γ * ((n : ℝ) ^ ν m)⁻¹) • E m := by
    simp only [hS, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have : ∀ r ∈ range m, ∑ ℓ ∈ s, (c ℓ * (((j ℓ * n : ℕ) : ℝ) ^ ν (r + 1))⁻¹) • E (r + 1)
        = ((if r + 1 = m then γ else 0) * ((n : ℝ) ^ ν (r + 1))⁻¹) • E (r + 1) := by
      intro r hr
      rw [← Finset.sum_smul, ← hmom r hr, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      push_cast
      rw [mul_pow, mul_inv]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_eq_single (m - 1)]
    · rw [Nat.sub_add_cancel hm, if_pos rfl]
    · intro r _ hr
      rw [if_neg (by omega), zero_mul, zero_smul]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hT : ∑ ℓ ∈ s, c ℓ • T = T := by rw [← Finset.sum_smul, hsum, one_smul]
  have hid : ∑ ℓ ∈ s, c ℓ • P (j ℓ * n) - T - (γ * ((n : ℝ) ^ ν m)⁻¹) • E m
      = ∑ ℓ ∈ s, c ℓ • (P (j ℓ * n) - T - S (j ℓ * n)) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [hT, hcomb]
  rw [hid]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  have hjn : 0 < j ℓ * n := Nat.mul_pos (hj ℓ hℓ) hn
  rw [norm_smul, Real.norm_eq_abs]
  have hb := hP _ hjn
  have hjR : (0 : ℝ) < j ℓ := by exact_mod_cast hj ℓ hℓ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc |c ℓ| * ‖P (j ℓ * n) - T - S (j ℓ * n)‖ ≤ |c ℓ| * (C / ((j ℓ * n : ℕ) : ℝ) ^ μ) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = |c ℓ| * ((j ℓ : ℝ) ^ μ)⁻¹ * C / (n : ℝ) ^ μ := by
        push_cast; rw [mul_pow]; field_simp


/-- **Sharpness of fixed-depth extrapolation (abstract weights).** If moreover `γ ≠ 0` and
`μ > ν_m`, then `n^{ν_m} ‖M_n − T‖ → |γ| ‖E_m‖`, and the rate `n^{−ν_m}` is attained iff
`E_m ≠ 0`. -/
theorem richardson_rate_of_moments (s : Finset ι) (j : ι → ℕ) (c : ι → ℝ)
    {m : ℕ} (hm : 1 ≤ m) (ν : ℕ → ℕ) {μ : ℕ} (hμ : ν m + 1 ≤ μ) {γ : ℝ} (hγ : γ ≠ 0)
    (hsum : ∑ ℓ ∈ s, c ℓ = 1)
    (hmom : ∀ r ∈ range m,
      ∑ ℓ ∈ s, c ℓ * ((j ℓ : ℝ) ^ ν (r + 1))⁻¹ = if r + 1 = m then γ else 0)
    (P : ℕ → V) (T : V) (E : ℕ → V) {C : ℝ}
    (hP : ∀ N : ℕ, 0 < N →
      ‖P N - T - ∑ r ∈ range m, ((N : ℝ) ^ ν (r + 1))⁻¹ • E (r + 1)‖ ≤ C / (N : ℝ) ^ μ)
    (hj : ∀ ℓ ∈ s, 0 < j ℓ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ν m * ‖∑ ℓ ∈ s, c ℓ • P (j ℓ * n) - T‖) atTop
      (𝓝 (|γ| * ‖E m‖)) ∧
    (Tendsto (fun n : ℕ => (n : ℝ) ^ ν m * ‖∑ ℓ ∈ s, c ℓ • P (j ℓ * n) - T‖) atTop (𝓝 0)
      ↔ E m = 0) := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hP 1 one_pos); simpa using this
  set D := (∑ ℓ ∈ s, |c ℓ| * ((j ℓ : ℝ) ^ μ)⁻¹) * C with hD
  have hD0 : 0 ≤ D := by
    refine mul_nonneg (Finset.sum_nonneg fun ℓ _ => ?_) hC; positivity
  have hexp : ∀ n : ℕ, 0 < n → ‖(fun n => ∑ ℓ ∈ s, c ℓ • P (j ℓ * n)) n - T
      - ((n : ℝ) ^ ν m)⁻¹ • (γ • E m)‖ ≤ D / (n : ℝ) ^ (ν m + 1) := by
    intro n hn
    have h := richardson_leading_term_of_moments s j c hm ν μ γ hsum hmom P T E hP hj hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [smul_smul, mul_comm]
    refine h.trans ?_
    rw [← hD]
    exact div_le_div_of_nonneg_left hD0 (by positivity) (pow_le_pow_right₀ hn1 hμ)
  have hlim := ChernoffProductNotes.ChernoffExactRate.tendsto_norm_rescaled_of_expansion _ T
    (γ • E m) (ν m) hexp
  rw [norm_smul, Real.norm_eq_abs] at hlim
  refine ⟨hlim, fun h0 => ?_, fun h0 => ?_⟩
  · have := tendsto_nhds_unique hlim h0
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (abs_eq_zero.mp h) hγ
    · exact norm_eq_zero.mp h
  · rw [h0, norm_zero, mul_zero] at hlim; exact hlim

end Abstract

section LagrangeNodes

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} [DecidableEq ι]

/-- The interpolation variable `x_ℓ = j_ℓ^{-p}` attached to the node `j_ℓ`. -/
noncomputable def nodeVar (j : ι → ℕ) (p : ℕ) (ℓ : ι) : ℝ := ((j ℓ : ℝ) ^ p)⁻¹

/-- The leading constant `γ_m = (−1)^{m−1} ∏ j_ℓ^{−p}`. -/
noncomputable def richardsonGamma (s : Finset ι) (j : ι → ℕ) (p : ℕ) : ℝ :=
  (-1) ^ (s.card - 1) * ∏ ℓ ∈ s, nodeVar j p ℓ

/-- Distinct nodes give distinct interpolation variables. -/
lemma nodeVar_injOn (s : Finset ι) (j : ι → ℕ) {p : ℕ} (hp : 1 ≤ p)
    (hinj : Set.InjOn j s) : Set.InjOn (nodeVar j p) s := by
  intro a ha b hb hab
  apply hinj ha hb
  have h : ((j a : ℝ) ^ p) = (j b : ℝ) ^ p := inv_injective hab
  have := (pow_left_inj₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by omega)).mp h
  exact_mod_cast this

/-- `γ_m ≠ 0`. -/
lemma richardsonGamma_ne_zero (s : Finset ι) (j : ι → ℕ) (p : ℕ) (hj : ∀ ℓ ∈ s, 0 < j ℓ) :
    richardsonGamma s j p ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun ℓ hℓ => ?_)
  have : (0 : ℝ) < j ℓ := by exact_mod_cast hj ℓ hℓ
  unfold nodeVar; positivity

/-- The Lagrange weights at `x_ℓ = j_ℓ^{−p}` satisfy the moment conditions with `ν_r = p r` and
`γ = γ_m`. -/
lemma richardson_moments (s : Finset ι) (j : ι → ℕ) {p : ℕ} (hp : 1 ≤ p)
    (hinj : Set.InjOn j s) (hs : s.Nonempty) :
    (∑ ℓ ∈ s, richardsonWeight s (nodeVar j p) ℓ = 1) ∧
    ∀ r ∈ range s.card, ∑ ℓ ∈ s, richardsonWeight s (nodeVar j p) ℓ *
      ((j ℓ : ℝ) ^ (p * (r + 1)))⁻¹ = if r + 1 = s.card then richardsonGamma s j p else 0 := by
  have hx := nodeVar_injOn s j hp hinj
  refine ⟨?_, fun r hr => ?_⟩
  · have := sum_richardsonWeight_mul_pow s _ hx hs.card_pos
    simpa using this
  · have hpow : ∀ ℓ, ((j ℓ : ℝ) ^ (p * (r + 1)))⁻¹ = nodeVar j p ℓ ^ (r + 1) := by
      intro ℓ; rw [nodeVar, inv_pow, pow_mul]
    simp only [hpow]
    have hr' := Finset.mem_range.mp hr
    split_ifs with h
    · rw [h]; exact sum_richardsonWeight_mul_pow_card s _ hx hs
    · rw [sum_richardsonWeight_mul_pow s _ hx (by omega), zero_pow (by omega)]

/-- **Exact leading term of `m`-node Richardson extrapolation.** For distinct positive nodes
`j_ℓ` (`ℓ ∈ s`, `m = #s ≥ 1`), `p ≥ 1`, Lagrange weights at `0` in the variable `n^{−p}`, and
`P N = T + ∑_{r=1}^{m} N^{−pr} E_r + O(N^{−μ})`:
`∑ c_ℓ P(j_ℓ n) = T + γ_m n^{−pm} E_m + O(n^{−μ})`, `γ_m = (−1)^{m−1} ∏ j_ℓ^{−p} ≠ 0`. -/
theorem richardson_exact_leading_term (s : Finset ι) (j : ι → ℕ) {p : ℕ} (hp : 1 ≤ p)
    (hinj : Set.InjOn j s) (hj : ∀ ℓ ∈ s, 0 < j ℓ) (hs : s.Nonempty) {μ : ℕ}
    (P : ℕ → V) (T : V) (E : ℕ → V) {C : ℝ}
    (hP : ∀ N : ℕ, 0 < N →
      ‖P N - T - ∑ r ∈ range s.card, ((N : ℝ) ^ (p * (r + 1)))⁻¹ • E (r + 1)‖
        ≤ C / (N : ℝ) ^ μ) {n : ℕ} (hn : 0 < n) :
    ‖∑ ℓ ∈ s, richardsonWeight s (nodeVar j p) ℓ • P (j ℓ * n) - T
        - (richardsonGamma s j p * ((n : ℝ) ^ (p * s.card))⁻¹) • E s.card‖
      ≤ (∑ ℓ ∈ s, |richardsonWeight s (nodeVar j p) ℓ| * ((j ℓ : ℝ) ^ μ)⁻¹) * C
          / (n : ℝ) ^ μ := by
  obtain ⟨h1, h2⟩ := richardson_moments s j hp hinj hs
  exact richardson_leading_term_of_moments s j _ hs.card_pos (fun r => p * r) μ _ h1 h2 P T E
    hP hj hn

/-- **Fixed-depth Richardson extrapolation is sharp.** If `μ ≥ pm + 1`, then
`n^{pm} ‖M_n − T‖ → |γ_m| ‖E_m‖`; the rate `n^{−pm}` is attained iff `E_m ≠ 0`. In particular
no fixed depth gives a rate faster than every power unless the coefficients vanish. -/
theorem richardson_exact_rate (s : Finset ι) (j : ι → ℕ) {p : ℕ} (hp : 1 ≤ p)
    (hinj : Set.InjOn j s) (hj : ∀ ℓ ∈ s, 0 < j ℓ) (hs : s.Nonempty) {μ : ℕ}
    (hμ : p * s.card + 1 ≤ μ) (P : ℕ → V) (T : V) (E : ℕ → V) {C : ℝ}
    (hP : ∀ N : ℕ, 0 < N →
      ‖P N - T - ∑ r ∈ range s.card, ((N : ℝ) ^ (p * (r + 1)))⁻¹ • E (r + 1)‖
        ≤ C / (N : ℝ) ^ μ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (p * s.card) *
      ‖∑ ℓ ∈ s, richardsonWeight s (nodeVar j p) ℓ • P (j ℓ * n) - T‖) atTop
      (𝓝 (|richardsonGamma s j p| * ‖E s.card‖)) ∧
    (Tendsto (fun n : ℕ => (n : ℝ) ^ (p * s.card) *
      ‖∑ ℓ ∈ s, richardsonWeight s (nodeVar j p) ℓ • P (j ℓ * n) - T‖) atTop (𝓝 0)
      ↔ E s.card = 0) := by
  obtain ⟨h1, h2⟩ := richardson_moments s j hp hinj hs
  exact richardson_rate_of_moments s j _ hs.card_pos (fun r => p * r) hμ
    (richardsonGamma_ne_zero s j p hj) h1 h2 P T E hP hj

end LagrangeNodes


section Koudjinan

/-- `∏_{i=1}^{m} (ℓ + i) · ℓ! = (m + ℓ)!`. -/
lemma prod_Icc_add_mul_factorial (ℓ m : ℕ) :
    (∏ i ∈ Finset.Icc 1 m, ((ℓ : ℝ) + i)) * (ℓ.factorial : ℝ) = ((m + ℓ).factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), mul_right_comm, ih,
      show m + 1 + ℓ = (m + ℓ) + 1 by ring, Nat.factorial_succ]
    push_cast; ring

/-- `∏_{1 ≤ i < ℓ} (ℓ − i) = (ℓ − 1)!`. -/
lemma prod_Ico_sub (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∏ i ∈ Finset.Ico 1 ℓ, ((ℓ : ℝ) - i) = ((ℓ - 1).factorial : ℝ) := by
  have h1 : ∏ i ∈ Finset.Ico 1 ℓ, ((ℓ : ℝ) - i) = ∏ i ∈ Finset.Ico 1 ℓ, (((ℓ - i : ℕ)) : ℝ) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have := (Finset.mem_Ico.mp hi).2
    rw [Nat.cast_sub this.le]
  rw [h1, Finset.prod_Ico_reflect (fun k => (k : ℝ)) 1 (Nat.le_succ ℓ),
    show ℓ + 1 - ℓ = 1 by omega, show ℓ + 1 - 1 = (ℓ - 1) + 1 by omega]
  have := congrArg (fun x : ℕ => (x : ℝ)) (Finset.prod_Ico_id_eq_factorial (ℓ - 1))
  push_cast at this
  exact this

/-- `∏_{i ∈ [1,m], i ≠ ℓ} (ℓ − i) = (−1)^{m−ℓ} (m−ℓ)! (ℓ−1)!`. -/
lemma prod_Icc_erase_sub (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (m : ℕ) (hm : ℓ ≤ m) :
    ∏ i ∈ (Finset.Icc 1 m).erase ℓ, ((ℓ : ℝ) - i)
      = (-1) ^ (m - ℓ) * ((m - ℓ).factorial : ℝ) * ((ℓ - 1).factorial : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have : (Finset.Icc 1 ℓ).erase ℓ = Finset.Ico 1 ℓ := by
      ext i; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [this, prod_Ico_sub ℓ hℓ]; simp
  | succ m hm ih =>
    have : (Finset.Icc 1 (m + 1)).erase ℓ = insert (m + 1) ((Finset.Icc 1 m).erase ℓ) := by
      ext i; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]; omega
    rw [this, Finset.prod_insert (by simp), ih, show m + 1 - ℓ = (m - ℓ) + 1 by omega,
      Nat.factorial_succ, pow_succ]
    push_cast
    rw [Nat.cast_sub hm]; ring

/-- `∏_{i ∈ [1,m], i ≠ ℓ} (ℓ² − i²) = (−1)^{m−ℓ} (m−ℓ)! (m+ℓ)! / (2ℓ²)`. -/
lemma prod_Icc_erase_sq_sub (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (m : ℕ) (hm : ℓ ≤ m) :
    ∏ i ∈ (Finset.Icc 1 m).erase ℓ, ((ℓ : ℝ) ^ 2 - (i : ℝ) ^ 2)
      = (-1) ^ (m - ℓ) * ((m - ℓ).factorial : ℝ) * ((m + ℓ).factorial : ℝ)
          / (2 * (ℓ : ℝ) ^ 2) := by
  have hsplit : ∏ i ∈ (Finset.Icc 1 m).erase ℓ, ((ℓ : ℝ) ^ 2 - (i : ℝ) ^ 2)
      = (∏ i ∈ (Finset.Icc 1 m).erase ℓ, ((ℓ : ℝ) - i)) *
        ∏ i ∈ (Finset.Icc 1 m).erase ℓ, ((ℓ : ℝ) + i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  have hmem : ℓ ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hℓ, hm⟩
  have hplus := Finset.mul_prod_erase (Finset.Icc 1 m) (fun i => (ℓ : ℝ) + i) hmem
  have hfac := prod_Icc_add_mul_factorial ℓ m
  rw [← hplus] at hfac
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hfl : (ℓ.factorial : ℝ) = ℓ * ((ℓ - 1).factorial : ℝ) := by
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
    simp [Nat.factorial_succ]
  rw [hsplit, prod_Icc_erase_sub ℓ hℓ m hm]
  rw [hfl] at hfac
  have hf1 : ((ℓ - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (ℓ - 1).factorial_ne_zero
  field_simp
  rw [← hfac]; ring

/-- The weights `c_ℓ = (−1)^{m−ℓ} 2 ℓ^{2m} / ((m−ℓ)! (m+ℓ)!)` (Koudjinan's weights). -/
noncomputable def koudjinanWeight (m ℓ : ℕ) : ℝ :=
  (-1) ^ (m - ℓ) * 2 * (ℓ : ℝ) ^ (2 * m) / (((m - ℓ).factorial : ℝ) * ((m + ℓ).factorial : ℝ))

/-- Koudjinan's weights are the Lagrange weights at `0` in the variable `n^{-2}` for the nodes
`1, …, m`. -/
theorem richardsonWeight_Icc_eq_koudjinanWeight (m ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc 1 m) :
    richardsonWeight (Finset.Icc 1 m) (nodeVar id 2) ℓ = koudjinanWeight m ℓ := by
  obtain ⟨hℓ1, hℓm⟩ := Finset.mem_Icc.mp hℓ
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have hfac : ∀ i ∈ (Finset.Icc 1 m).erase ℓ,
      Polynomial.eval 0 (Lagrange.basisDivisor (nodeVar id 2 ℓ) (nodeVar id 2 i))
        = (ℓ : ℝ) ^ 2 / ((ℓ : ℝ) ^ 2 - (i : ℝ) ^ 2) := by
    intro i hi
    obtain ⟨hiℓ, hi'⟩ := Finset.mem_erase.mp hi
    have hi1 := (Finset.mem_Icc.mp hi').1
    have hiR : (0 : ℝ) < i := by exact_mod_cast hi1
    have hne : (ℓ : ℝ) ^ 2 - (i : ℝ) ^ 2 ≠ 0 := by
      intro h
      have : (ℓ : ℝ) = i := by nlinarith [sq_nonneg ((ℓ : ℝ) - i), sq_nonneg ((ℓ : ℝ) + i)]
      exact hiℓ (by exact_mod_cast this.symm)
    have hne' : ((ℓ : ℝ) ^ 2)⁻¹ - ((i : ℝ) ^ 2)⁻¹ ≠ 0 := by
      intro h
      apply hne
      have h2 : ((ℓ : ℝ) ^ 2)⁻¹ = ((i : ℝ) ^ 2)⁻¹ := sub_eq_zero.mp h
      rw [inv_inj] at h2; rw [h2, sub_self]
    have hne'' : (i : ℝ) ^ 2 - (ℓ : ℝ) ^ 2 ≠ 0 := fun h => hne (by linear_combination -h)
    simp only [Lagrange.basisDivisor, nodeVar, id, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    field_simp
    ring
  rw [richardsonWeight, Lagrange.basis, ← Polynomial.coe_evalRingHom, map_prod]
  simp only [Polynomial.coe_evalRingHom]
  rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_erase_of_mem hℓ, Nat.card_Icc, prod_Icc_erase_sq_sub ℓ hℓ1 m hℓm,
    koudjinanWeight]
  have h1 : ((m - ℓ).factorial : ℝ) ≠ 0 := by exact_mod_cast (m - ℓ).factorial_ne_zero
  have h2 : ((m + ℓ).factorial : ℝ) ≠ 0 := by exact_mod_cast (m + ℓ).factorial_ne_zero
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show k + 1 + 1 - 1 - 1 = k by omega,
    show (ℓ : ℝ) ^ (2 * (k + 1)) = ((ℓ : ℝ) ^ 2) ^ k * (ℓ : ℝ) ^ 2 by ring]
  have hsq : ((-1 : ℝ) ^ (k + 1 - ℓ)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  field_simp
  exact hsq.symm

/-- `∏_{ℓ=1}^{m} ℓ = m!`. -/
lemma prod_Icc_natCast (m : ℕ) : ∏ ℓ ∈ Finset.Icc 1 m, (ℓ : ℝ) = (m.factorial : ℝ) := by
  have := Finset.prod_Ico_id_eq_factorial m
  rw [show Finset.Icc 1 m = Finset.Ico 1 (m + 1) by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
  have := congrArg (fun x : ℕ => (x : ℝ)) this
  push_cast at this
  exact this

/-- For the nodes `1, …, m` and `p = 2`: `γ_m = (−1)^{m−1} / (m!)²`. -/
theorem richardsonGamma_Icc_two (m : ℕ) :
    richardsonGamma (Finset.Icc 1 m) id 2 = (-1) ^ (m - 1) / ((m.factorial : ℝ) ^ 2) := by
  rw [richardsonGamma, Nat.card_Icc, show m + 1 - 1 = m by omega]
  simp only [nodeVar, id, Finset.prod_inv_distrib, Finset.prod_pow, prod_Icc_natCast]
  rw [div_eq_mul_inv]

/-- For the nodes `1, …, m` and `p = 1`: `γ_m = (−1)^{m−1} / m!`. -/
theorem richardsonGamma_Icc_one (m : ℕ) :
    richardsonGamma (Finset.Icc 1 m) id 1 = (-1) ^ (m - 1) / (m.factorial : ℝ) := by
  rw [richardsonGamma, Nat.card_Icc, show m + 1 - 1 = m by omega]
  simp only [nodeVar, id, pow_one, Finset.prod_inv_distrib, prod_Icc_natCast]
  rw [div_eq_mul_inv]

end Koudjinan


section KoudjinanCorollary

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `#[1, m] = m`. -/
lemma card_Icc_one (m : ℕ) : (Finset.Icc 1 m).card = m := by rw [Nat.card_Icc]; omega

/-- **Koudjinan's weights: exact leading term.** For the nodes `1, …, m`, `p = 2` and the weights
`c_ℓ = (−1)^{m−ℓ} 2 ℓ^{2m} / ((m−ℓ)! (m+ℓ)!)`:
`∑ c_ℓ P(ℓ n) = T + (−1)^{m−1}/(m!)² · n^{−2m} E_m + O(n^{−μ})`. -/
theorem koudjinan_exact_leading_term {m : ℕ} (hm : 1 ≤ m) {μ : ℕ}
    (P : ℕ → V) (T : V) (E : ℕ → V) {C : ℝ}
    (hP : ∀ N : ℕ, 0 < N →
      ‖P N - T - ∑ r ∈ range m, ((N : ℝ) ^ (2 * (r + 1)))⁻¹ • E (r + 1)‖ ≤ C / (N : ℝ) ^ μ)
    {n : ℕ} (hn : 0 < n) :
    ‖∑ ℓ ∈ Finset.Icc 1 m, koudjinanWeight m ℓ • P (ℓ * n) - T
        - ((-1) ^ (m - 1) / ((m.factorial : ℝ) ^ 2) * ((n : ℝ) ^ (2 * m))⁻¹) • E m‖
      ≤ (∑ ℓ ∈ Finset.Icc 1 m, |koudjinanWeight m ℓ| * ((ℓ : ℝ) ^ μ)⁻¹) * C
          / (n : ℝ) ^ μ := by
  have hs : (Finset.Icc 1 m).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  have h := richardson_exact_leading_term (Finset.Icc 1 m) id (p := 2) (by norm_num)
    (fun a _ b _ hab => hab) (fun ℓ hℓ => (Finset.mem_Icc.mp hℓ).1) hs P T E
    (by rw [card_Icc_one]; exact hP) hn
  rw [card_Icc_one, richardsonGamma_Icc_two] at h
  have e1 : ∑ ℓ ∈ Finset.Icc 1 m, koudjinanWeight m ℓ • P (ℓ * n)
      = ∑ ℓ ∈ Finset.Icc 1 m, richardsonWeight (Finset.Icc 1 m) (nodeVar id 2) ℓ
          • P (id ℓ * n) :=
    Finset.sum_congr rfl fun ℓ hℓ => by rw [richardsonWeight_Icc_eq_koudjinanWeight m ℓ hℓ]; rfl
  have e2 : ∑ ℓ ∈ Finset.Icc 1 m, |koudjinanWeight m ℓ| * ((ℓ : ℝ) ^ μ)⁻¹
      = ∑ ℓ ∈ Finset.Icc 1 m, |richardsonWeight (Finset.Icc 1 m) (nodeVar id 2) ℓ|
          * (((id ℓ : ℕ) : ℝ) ^ μ)⁻¹ :=
    Finset.sum_congr rfl fun ℓ hℓ => by rw [richardsonWeight_Icc_eq_koudjinanWeight m ℓ hℓ]; rfl
  rw [e1, e2]; exact h

/-- **Koudjinan's weights: the rate `n^{-2m}` is exact iff `E_m ≠ 0`.** -/
theorem koudjinan_exact_rate {m : ℕ} (hm : 1 ≤ m) {μ : ℕ} (hμ : 2 * m + 1 ≤ μ)
    (P : ℕ → V) (T : V) (E : ℕ → V) {C : ℝ}
    (hP : ∀ N : ℕ, 0 < N →
      ‖P N - T - ∑ r ∈ range m, ((N : ℝ) ^ (2 * (r + 1)))⁻¹ • E (r + 1)‖ ≤ C / (N : ℝ) ^ μ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * m) *
      ‖∑ ℓ ∈ Finset.Icc 1 m, koudjinanWeight m ℓ • P (ℓ * n) - T‖) atTop
      (𝓝 (‖E m‖ / (m.factorial : ℝ) ^ 2)) ∧
    (Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * m) *
      ‖∑ ℓ ∈ Finset.Icc 1 m, koudjinanWeight m ℓ • P (ℓ * n) - T‖) atTop (𝓝 0)
      ↔ E m = 0) := by
  have hs : (Finset.Icc 1 m).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  have h := richardson_exact_rate (Finset.Icc 1 m) id (p := 2) (μ := μ) (by norm_num)
    (fun a _ b _ hab => hab) (fun ℓ hℓ => (Finset.mem_Icc.mp hℓ).1) hs
    (by rw [card_Icc_one]; exact hμ) P T E (by rw [card_Icc_one]; exact hP)
  have hw : ∀ n : ℕ, ∑ ℓ ∈ Finset.Icc 1 m, richardsonWeight (Finset.Icc 1 m) (nodeVar id 2) ℓ
      • P (id ℓ * n) = ∑ ℓ ∈ Finset.Icc 1 m, koudjinanWeight m ℓ • P (ℓ * n) := fun n =>
    Finset.sum_congr rfl fun ℓ hℓ => by rw [richardsonWeight_Icc_eq_koudjinanWeight m ℓ hℓ]; rfl
  simp only [hw, card_Icc_one, richardsonGamma_Icc_two] at h
  have hg : |(-1 : ℝ) ^ (m - 1) / (m.factorial : ℝ) ^ 2| * ‖E m‖
      = ‖E m‖ / (m.factorial : ℝ) ^ 2 := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]; ring
  rwa [hg] at h

/-- The two-node weights: `c₁ = −1/3`, `c₂ = 4/3`. -/
lemma koudjinanWeight_two : koudjinanWeight 2 1 = -1 / 3 ∧ koudjinanWeight 2 2 = 4 / 3 := by
  constructor <;> norm_num [koudjinanWeight, Nat.factorial]

end KoudjinanCorollary

/-! ## Part C. A two-node combination is not a single Chernoff product -/

section NotSingleProduct

/-- `(c₁u₁ + c₂u₂)² − (c₁u₁² + c₂u₂²) = 4(u₁ − u₂)²/9` for `c = (−1/3, 4/3)`. -/
lemma two_node_square_defect (u₁ u₂ : ℝ) :
    (-1 / 3 * u₁ + 4 / 3 * u₂) ^ 2 - (-1 / 3 * u₁ ^ 2 + 4 / 3 * u₂ ^ 2)
      = 4 * (u₁ - u₂) ^ 2 / 9 := by ring

/-- If `u₁ ≠ u₂`, no complex number `s` satisfies both `s = c₁u₁ + c₂u₂` and
`s² = c₁u₁² + c₂u₂²`. -/
lemma two_node_not_power (u₁ u₂ : ℝ) (h : u₁ ≠ u₂) (s : ℂ)
    (h1 : ((-1 / 3 * u₁ + 4 / 3 * u₂ : ℝ) : ℂ) = s)
    (h2 : ((-1 / 3 * u₁ ^ 2 + 4 / 3 * u₂ ^ 2 : ℝ) : ℂ) = s ^ 2) : False := by
  rw [← h1, ← Complex.ofReal_pow, Complex.ofReal_inj] at h2
  have := two_node_square_defect u₁ u₂
  rw [h2, sub_self] at this
  have hsq : (u₁ - u₂) ^ 2 = 0 := by linarith
  exact h (sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq))

/-- The Fourier symbol `u_j(τ, ξ) = exp(−j² sin²(τξ/j)/τ)` of `S₂(τ/j)^j`, where `S₂(h)` is the
exponential of the second difference quotient with step `h` (heat equation). -/
noncomputable def heatStepSymbol (j : ℕ) (τ ξ : ℝ) : ℝ :=
  Real.exp (-((j : ℝ) ^ 2 * Real.sin (τ * ξ / j) ^ 2 / τ))

/-- `u₁(1, π) = 1`. -/
lemma heatStepSymbol_one_pi : heatStepSymbol 1 1 Real.pi = 1 := by
  simp [heatStepSymbol]

/-- `u₂(1, π) = e^{−4}`. -/
lemma heatStepSymbol_two_pi : heatStepSymbol 2 1 Real.pi = Real.exp (-4) := by
  simp only [heatStepSymbol, one_mul, div_one]
  norm_num [Real.sin_pi_div_two]

/-- **The two-node multiproduct for the heat symbol is not a single Chernoff product.** With
`t = nτ`, the symbol of `c₁ S₂(t/n)^n + c₂ S₂(t/(2n))^{2n}` is `c₁ u₁^n + c₂ u₂^n`. No function
`S(τ, ξ)` satisfies `c₁ u₁^n + c₂ u₂^n = S^n` for all `n ≥ 1`: at `τ = 1`, `ξ = π`,
`u₁ = 1 ≠ e^{−4} = u₂`, and `n = 1, 2` contradict `two_node_square_defect`. -/
theorem heat_two_node_multiproduct_not_chernoff_power :
    ¬ ∃ S : ℝ → ℝ → ℂ, ∀ n : ℕ, 1 ≤ n → ∀ τ ξ : ℝ, 0 < τ →
      (((-1 / 3) * heatStepSymbol 1 τ ξ ^ n + (4 / 3) * heatStepSymbol 2 τ ξ ^ n : ℝ) : ℂ)
        = S τ ξ ^ n := by
  rintro ⟨S, hS⟩
  have h1 := hS 1 le_rfl 1 Real.pi one_pos
  have h2 := hS 2 (by norm_num) 1 Real.pi one_pos
  simp only [pow_one] at h1
  refine two_node_not_power (heatStepSymbol 1 1 Real.pi) (heatStepSymbol 2 1 Real.pi) ?_
    (S 1 Real.pi) h1 h2
  rw [heatStepSymbol_one_pi, heatStepSymbol_two_pi]
  intro h
  have : Real.exp (-4) < 1 := by simp
  linarith

end NotSingleProduct

end ChernoffProductNotes.ChernoffSuperfastTangency
