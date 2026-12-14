import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# The extrapolation threshold for the shifted Remizov function

The shifted Remizov function has Fourier symbol `cos²(ξ √τ)`; the Chernoff products on the
Fourier mode `ξ` are `cos^{2n}(ξ √(t/n))`. Write
`cosRoot x = ∑ₖ (-1)ᵏ xᵏ / (2k)!`,
so that `cosRoot (ξ² τ) = cos (ξ √τ)` without square roots.

**Results.**
1. `hasSum_cosRoot`, `summable_cosRoot`: the series converges for every real `x`;
   `cosRoot_eq_cos` (`x ≥ 0`): `cosRoot x = cos √x`; `cosRoot_eq_cosh` (`x ≤ 0`):
   `cosRoot x = cosh √(-x)`.
2. `cosRoot_pos`: `cosRoot x > 0` for all `x < π²/4`; `cosRoot_pi_sq_div_four`:
   `cosRoot (π²/4) = 0`. So `π²/4` is the first zero.
3. `analyticAt_cosRoot`: `cosRoot` is real-analytic on all of `ℝ` (its power series has infinite
   radius, `radius_cosRootSeries`). `analyticAt_log_symbol`, `analyticAt_log_symbol_div`: for
   `t > 0`, `ξ ≠ 0`, the functions `h ↦ log (cosRoot (ξ² t h)²)` (for every `h < h*`) and
   `h ↦ log (cosRoot (ξ² t h)²) / h` (for `0 < h < h*`) are real-analytic, where
   `h* = π² / (4 t ξ²)`; `symbol_pos_of_lt`, `symbol_eq_zero_at_threshold`: the symbol
   `cosRoot (ξ² t h)²` is positive for `h < h*` and vanishes at `h = h*`.
4. `chernoff_product_pos_and_exp`: for band-limited data `|ξ| ≤ K` and every
   `n > 4 t K² / π²` the products `cos^{2n}(ξ √(t/n))` are positive and equal
   `exp (n · log cosRoot (ξ² t/n)²)`. `chernoff_product_threshold_iff`: sharp `n`-threshold —
   for `n ≥ 1`, all band-limited products are positive iff `n > 4 t K² / π²`
   (at `n ≤ 4tK²/π²` the mode `ξ = (π/2) √(n/t)`, `|ξ| ≤ K`, gives the product `0`).
5. Radius. `radius_le_threshold`, `radius_le_threshold_div`: any power-series expansion at
   `h = 0` of `h ↦ log (cosRoot (a h)²)` or of `h ↦ log (cosRoot (a h)²) / h`
   (`a = ξ² t > 0`; the value at `0` may be anything, e.g. the removable value) has radius at most
   `h* = π²/(4a)`: the function tends to `-∞` as `h ↑ h*`, which contradicts continuity on the
   disc of convergence.
6. Matching lower bound. `cosRootC_ne_zero`: the complex series `cosRootC` (entire,
   `analyticAt_cosRootC`) has no zero in `‖z‖ < π²/4` (its zeros are `((2k+1)π/2)²`).
   `exists_log_cosRootC`: hence (primitive of `C'/C` on a disc) there is a holomorphic `L` on that
   disc with `L 0 = 0`, `exp ∘ L = cosRootC`; `log_cosRootC_real`: on the real segment
   `L x = log (cosRoot x)`. `log_symbol_series_radius_ge`: the Taylor series of `2L` converges on
   the whole disc `‖z‖ < π²/4` and sums to `log (cosRoot x ²)` for real `|x| < π²/4`;
   `log_symbol_h_series_radius_ge`: the same in the variable `h` with radius `π²/(4A)`, `A = ξ² t`.
   With item 5: **the radius of convergence of the `h`-expansion of `log cos²(ξ√(th))` (and of the
   `1/n`-expansion) is exactly `h* = π²/(4tξ²)`.**

Remark (not a statement of this file): below the threshold `N ≤ 4tK²/π²` polynomial
extrapolation in `h = 1/n` at integer nodes can still converge in exact arithmetic; what is sharp
is the convergence of the series in `h` and the uniform geometric bound, i.e. the radius.
-/

open Real Filter Topology Set
open scoped Nat ENNReal

namespace ChernoffProductNotes.RemizovExtrapolationThreshold

/-! ## 1. The series `cosRoot` -/

/-- Coefficients `(-1)ᵏ / (2k)!`. -/
noncomputable def coef (k : ℕ) : ℝ := (-1) ^ k / ((2 * k)! : ℝ)

/-- `cosRoot x = ∑ₖ (-1)ᵏ xᵏ / (2k)!`, so that `cosRoot (ξ² τ) = cos (ξ √τ)`. -/
noncomputable def cosRoot (x : ℝ) : ℝ := ∑' k : ℕ, (-1) ^ k * x ^ k / ((2 * k)! : ℝ)

lemma norm_term_le (x : ℝ) (k : ℕ) :
    ‖(-1 : ℝ) ^ k * x ^ k / ((2 * k)! : ℝ)‖ ≤ |x| ^ k / (k ! : ℝ) := by
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
    Nat.abs_cast]
  have h1 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h2 : (k ! : ℝ) ≤ (2 * k)! := by exact_mod_cast Nat.factorial_le (by omega)
  exact div_le_div_of_nonneg_left (by positivity) h1 h2

/-- The series defining `cosRoot` converges for every real `x`. -/
theorem summable_cosRoot (x : ℝ) :
    Summable fun k : ℕ => (-1 : ℝ) ^ k * x ^ k / ((2 * k)! : ℝ) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial |x|) (norm_term_le x)

theorem hasSum_cosRoot (x : ℝ) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * x ^ k / ((2 * k)! : ℝ)) (cosRoot x) :=
  (summable_cosRoot x).hasSum

/-- For `x ≥ 0`, `cosRoot x = cos √x`. -/
theorem cosRoot_eq_cos {x : ℝ} (hx : 0 ≤ x) : cosRoot x = cos (√x) := by
  have h := Real.hasSum_cos (√x)
  have e : (fun n : ℕ => (-1 : ℝ) ^ n * √x ^ (2 * n) / ((2 * n)! : ℝ)) =
      fun k : ℕ => (-1 : ℝ) ^ k * x ^ k / ((2 * k)! : ℝ) := by
    funext n; rw [pow_mul, Real.sq_sqrt hx]
  rw [e] at h
  exact (hasSum_cosRoot x).unique h

/-- For `x ≤ 0`, `cosRoot x = cosh √(-x)`. -/
theorem cosRoot_eq_cosh {x : ℝ} (hx : x ≤ 0) : cosRoot x = cosh (√(-x)) := by
  have h := Real.hasSum_cosh (√(-x))
  have e : (fun n : ℕ => √(-x) ^ (2 * n) / ((2 * n)! : ℝ)) =
      fun k : ℕ => (-1 : ℝ) ^ k * x ^ k / ((2 * k)! : ℝ) := by
    funext n; rw [pow_mul, Real.sq_sqrt (by linarith), ← mul_pow]; ring_nf
  rw [e] at h
  exact (hasSum_cosRoot x).unique h

/-- `cosRoot (ξ² τ) = cos (ξ √τ)` for `τ ≥ 0`. -/
theorem cosRoot_sq_mul {ξ τ : ℝ} (hτ : 0 ≤ τ) : cosRoot (ξ ^ 2 * τ) = cos (ξ * √τ) := by
  rw [cosRoot_eq_cos (by positivity), Real.sqrt_mul (sq_nonneg ξ), Real.sqrt_sq_eq_abs,
    ← cos_abs (ξ * √τ), abs_mul, abs_of_nonneg (Real.sqrt_nonneg τ)]

/-! ## 2. Positivity up to the first zero `π²/4` -/

theorem sqrt_pi_sq_div_four : √(π ^ 2 / 4) = π / 2 := by
  rw [show π ^ 2 / 4 = (π / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- `cosRoot x > 0` for every `x < π²/4`. -/
theorem cosRoot_pos {x : ℝ} (hx : x < π ^ 2 / 4) : 0 < cosRoot x := by
  rcases le_total x 0 with h | h
  · rw [cosRoot_eq_cosh h]; exact cosh_pos _
  · rw [cosRoot_eq_cos h]
    have hs : √x < π / 2 := by
      rw [← sqrt_pi_sq_div_four]; exact Real.sqrt_lt_sqrt h hx
    exact cos_pos_of_mem_Ioo ⟨by linarith [Real.sqrt_nonneg x, pi_pos], hs⟩

/-- `cosRoot (π²/4) = 0`: the first zero. -/
theorem cosRoot_pi_sq_div_four : cosRoot (π ^ 2 / 4) = 0 := by
  rw [cosRoot_eq_cos (by positivity), sqrt_pi_sq_div_four, cos_pi_div_two]

/-! ## 3. Analyticity -/

/-- The power series of `cosRoot` at `0`. -/
noncomputable def cosRootSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ coef

/-- The power series of `cosRoot` has infinite radius of convergence. -/
theorem radius_cosRootSeries : cosRootSeries.radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => ?_
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (r : ℝ)) fun k => ?_
  rw [cosRootSeries, FormalMultilinearSeries.ofScalars_norm, coef]
  have := norm_term_le (r : ℝ) k
  simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast, NNReal.abs_eq] at this ⊢
  calc 1 / ((2 * k)! : ℝ) * (r : ℝ) ^ k = (r : ℝ) ^ k / ((2 * k)! : ℝ) := by ring
    _ ≤ _ := this

theorem cosRootSeries_sum : cosRootSeries.sum = cosRoot := by
  funext x
  change FormalMultilinearSeries.ofScalarsSum coef x = cosRoot x
  rw [FormalMultilinearSeries.ofScalars_sum_eq, cosRoot]
  refine tsum_congr fun k => ?_
  simp only [coef, smul_eq_mul]; ring

/-- `cosRoot` is real-analytic on all of `ℝ`. -/
theorem analyticAt_cosRoot (x : ℝ) : AnalyticAt ℝ cosRoot x := by
  have h := cosRootSeries.hasFPowerSeriesOnBall (by rw [radius_cosRootSeries]; simp)
  rw [radius_cosRootSeries, cosRootSeries_sum] at h
  exact h.analyticAt_of_mem (by simp)

theorem continuous_cosRoot : Continuous cosRoot :=
  continuous_iff_continuousAt.2 fun x => (analyticAt_cosRoot x).continuousAt

/-- The symbol `cosRoot (a h)²` is positive for `a h < π²/4`. -/
theorem symbol_pos_of_lt {a h : ℝ} (hah : a * h < π ^ 2 / 4) : 0 < cosRoot (a * h) ^ 2 :=
  pow_pos (cosRoot_pos hah) 2

/-- The threshold `h* = π²/(4 t ξ²)`: `ξ² t h < π²/4 ↔ h < h*`. -/
theorem lt_threshold_iff {t ξ h : ℝ} (ht : 0 < t) (hξ : ξ ≠ 0) :
    ξ ^ 2 * t * h < π ^ 2 / 4 ↔ h < π ^ 2 / (4 * t * ξ ^ 2) := by
  have hp : 0 < ξ ^ 2 * t := by positivity
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * t * ξ ^ 2), lt_div_iff₀ (by norm_num : (0 : ℝ) < 4),
    show h * (4 * t * ξ ^ 2) = ξ ^ 2 * t * h * 4 by ring]

/-- The symbol vanishes exactly at `h = h*`. -/
theorem symbol_eq_zero_at_threshold {t ξ : ℝ} (ht : 0 < t) (hξ : ξ ≠ 0) :
    cosRoot (ξ ^ 2 * t * (π ^ 2 / (4 * t * ξ ^ 2))) = 0 := by
  have : ξ ^ 2 * t * (π ^ 2 / (4 * t * ξ ^ 2)) = π ^ 2 / 4 := by
    field_simp
  rw [this, cosRoot_pi_sq_div_four]

/-- `h ↦ log (cosRoot (a h)²)` is real-analytic wherever `a h < π²/4`. -/
theorem analyticAt_log_symbol {a h : ℝ} (hah : a * h < π ^ 2 / 4) :
    AnalyticAt ℝ (fun s => Real.log (cosRoot (a * s) ^ 2)) h := by
  have hlin : AnalyticAt ℝ (fun s : ℝ => a * s) h := analyticAt_const.mul analyticAt_id
  have hc : AnalyticAt ℝ (fun s => cosRoot (a * s)) h :=
    (analyticAt_cosRoot (a * h)).comp hlin
  exact (hc.pow 2).log (symbol_pos_of_lt hah)

/-- **Analyticity below the threshold.** For `t > 0`, `ξ ≠ 0` and `0 < h < h* = π²/(4tξ²)`,
the symbol `cosRoot (ξ² t h)² = cos²(ξ √(t h))` is positive and
`h ↦ log (cosRoot (ξ² t h)²) / h` is real-analytic at `h`. -/
theorem analyticAt_log_symbol_div {t ξ h : ℝ} (ht : 0 < t) (hξ : ξ ≠ 0) (h0 : 0 < h)
    (hh : h < π ^ 2 / (4 * t * ξ ^ 2)) :
    0 < cosRoot (ξ ^ 2 * t * h) ^ 2 ∧
      AnalyticAt ℝ (fun s => Real.log (cosRoot (ξ ^ 2 * t * s) ^ 2) / s) h := by
  have hah := (lt_threshold_iff ht hξ).2 hh
  exact ⟨symbol_pos_of_lt hah, (analyticAt_log_symbol hah).div analyticAt_id h0.ne'⟩

/-! ## 4. Band-limited data: the `n`-threshold -/

/-- **Chernoff products below the threshold.** For `t > 0`, `|ξ| ≤ K` and every natural
`n > 4 t K² / π²`, the products `cos^{2n}(ξ √(t/n))` are positive and equal
`exp (n · log cosRoot (ξ² t/n)²)`. -/
theorem chernoff_product_pos_and_exp {t K ξ : ℝ} {n : ℕ} (ht : 0 < t) (hξ : |ξ| ≤ K)
    (hn : 4 * t * K ^ 2 / π ^ 2 < n) :
    0 < cos (ξ * √(t / n)) ^ (2 * n) ∧
      cos (ξ * √(t / n)) ^ (2 * n) = Real.exp (n * Real.log (cosRoot (ξ ^ 2 * (t / n)) ^ 2)) := by
  have hK : 0 ≤ K := (abs_nonneg ξ).trans hξ
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hn' : 4 * t * K ^ 2 < n * π ^ 2 := by
    rwa [div_lt_iff₀ (by positivity)] at hn
  have hξK : ξ ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg ξ) hξ 2
  have hx : ξ ^ 2 * (t / n) < π ^ 2 / 4 := by
    rw [mul_div_assoc', div_lt_div_iff₀ hnpos (by norm_num)]
    nlinarith
  have hc := cosRoot_pos hx
  rw [cosRoot_sq_mul (by positivity)] at hc
  refine ⟨pow_pos hc _, ?_⟩
  rw [cosRoot_sq_mul (by positivity), Real.exp_nat_mul, Real.exp_log (by positivity), pow_mul]

/-- **Sharp `n`-threshold.** For `t > 0`, `K ≥ 0` and `n ≥ 1`: all band-limited products
`cos^{2n}(ξ √(t/n))`, `|ξ| ≤ K`, are positive iff `n > 4 t K² / π²`. -/
theorem chernoff_product_threshold_iff {t K : ℝ} {n : ℕ} (ht : 0 < t) (hK : 0 ≤ K) (hn : 1 ≤ n) :
    (∀ ξ, |ξ| ≤ K → 0 < cos (ξ * √(t / n)) ^ (2 * n)) ↔ 4 * t * K ^ 2 / π ^ 2 < n := by
  refine ⟨fun H => ?_, fun hn' ξ hξ => (chernoff_product_pos_and_exp ht hξ hn').1⟩
  by_contra hle
  push Not at hle
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set ξ₀ := π / 2 * √(n / t) with hξ₀
  have hξ₀nn : 0 ≤ ξ₀ := by positivity
  have hsq : ξ₀ ^ 2 = π ^ 2 * n / (4 * t) := by
    rw [hξ₀, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hle' : π ^ 2 * n ≤ 4 * t * K ^ 2 := by
    rwa [le_div_iff₀ (by positivity), mul_comm] at hle
  have hξ₀K : |ξ₀| ≤ K := by
    rw [abs_of_nonneg hξ₀nn]
    exact (pow_le_pow_iff_left₀ hξ₀nn hK two_ne_zero).1 (by
      rw [hsq, div_le_iff₀ (by positivity)]; linarith)
  have hval : ξ₀ * √(t / n) = π / 2 := by
    rw [hξ₀, mul_assoc, ← Real.sqrt_mul (by positivity), div_mul_div_comm, mul_comm (n : ℝ) t,
      div_self (by positivity), Real.sqrt_one, mul_one]
  have := H ξ₀ hξ₀K
  rw [hval, cos_pi_div_two, zero_pow (by omega)] at this
  exact lt_irrefl _ this

/-! ## 5. Radius of the `h`-expansion -/

/-- Near `h* = π²/(4a)` from the left, `log (cosRoot (a h)²) → -∞`. -/
theorem tendsto_log_symbol_atBot {a : ℝ} (ha : 0 < a) :
    Tendsto (fun h => Real.log (cosRoot (a * h) ^ 2)) (𝓝[<] (π ^ 2 / (4 * a))) atBot := by
  set hs := π ^ 2 / (4 * a)
  have hzero : cosRoot (a * hs) = 0 := by
    have : a * hs = π ^ 2 / 4 := by simp only [hs]; field_simp
    rw [this, cosRoot_pi_sq_div_four]
  have hcont : Tendsto (fun h => cosRoot (a * h) ^ 2) (𝓝[<] hs) (𝓝 0) := by
    have : Continuous fun h => cosRoot (a * h) ^ 2 :=
      (continuous_cosRoot.comp (continuous_const.mul continuous_id)).pow 2
    have h2 := this.tendsto hs
    simp only [hzero] at h2
    rw [show (0 : ℝ) = 0 ^ 2 by norm_num]
    simpa using tendsto_nhdsWithin_of_tendsto_nhds h2
  have hpos : ∀ᶠ h in 𝓝[<] hs, cosRoot (a * h) ^ 2 ∈ Ioi (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    refine symbol_pos_of_lt ?_
    have : a * h < a * hs := mul_lt_mul_of_pos_left hh ha
    have e : a * hs = π ^ 2 / 4 := by simp only [hs]; field_simp
    linarith
  exact Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hcont, hpos⟩)

/-- A function with a power-series expansion on `B(0, r)` cannot tend to `-∞` at a point of the
open ball. -/
lemma radius_le_of_tendsto_atBot {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p 0 r) {b : ℝ} (hb : 0 < b)
    (hlim : Tendsto f (𝓝[<] b) atBot) : r ≤ ENNReal.ofReal b := by
  by_contra hr
  push Not at hr
  have hmem : b ∈ Metric.eball (0 : ℝ) r := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, abs_of_pos hb]
    exact hr
  have hca : ContinuousAt f b := by
    have := hf.continuousOn.continuousAt (Metric.isOpen_eball.mem_nhds hmem)
    simpa using this
  exact not_tendsto_nhds_of_tendsto_atBot hlim (f b)
    (tendsto_nhdsWithin_of_tendsto_nhds hca.tendsto)

/-- **Radius of the `h`-expansion is at most `h*`.** For `a = ξ² t > 0`, any power-series
expansion at `0` of a function agreeing with `log (cosRoot (a h)²)` on `(0, h*)` has radius at
most `h* = π²/(4a)`. -/
theorem radius_le_threshold {a : ℝ} (ha : 0 < a) {G : ℝ → ℝ}
    (hG : ∀ h ∈ Ioo 0 (π ^ 2 / (4 * a)), G h = Real.log (cosRoot (a * h) ^ 2))
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall G p 0 r) :
    r ≤ ENNReal.ofReal (π ^ 2 / (4 * a)) := by
  have hb : 0 < π ^ 2 / (4 * a) := by positivity
  refine radius_le_of_tendsto_atBot hp hb ?_
  refine (tendsto_log_symbol_atBot ha).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hb] with h hh
  exact (hG h hh).symm

/-- **Radius of the `1/n`-expansion is at most `h*`.** The same for
`h ↦ log (cosRoot (a h)²) / h` (so that `n · log cos²(ξ√(t/n))` is its value at `h = 1/n`); the
value at `h = 0` is irrelevant. -/
theorem radius_le_threshold_div {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : ∀ h ∈ Ioo 0 (π ^ 2 / (4 * a)), g h = Real.log (cosRoot (a * h) ^ 2) / h)
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall g p 0 r) :
    r ≤ ENNReal.ofReal (π ^ 2 / (4 * a)) := by
  set hs := π ^ 2 / (4 * a)
  have hb : 0 < hs := by positivity
  refine radius_le_of_tendsto_atBot hp hb ?_
  have hL := tendsto_log_symbol_atBot ha
  have hL' : Tendsto (fun h => Real.log (cosRoot (a * h) ^ 2) / hs) (𝓝[<] hs) atBot :=
    hL.atBot_div_const hb
  refine tendsto_atBot_mono' _ ?_ hL'
  filter_upwards [Ioo_mem_nhdsLT hb, hL.eventually (eventually_lt_atBot 0)] with h hh hneg
  rw [hg h hh]
  rw [div_le_div_iff₀ hh.1 hb]
  nlinarith [hh.1, hh.2]

/-! ## The complex series has no zero in the disc `‖z‖ < π²/4` -/

/-- The complex series `∑ₖ (-1)ᵏ zᵏ / (2k)!`. -/
noncomputable def cosRootC (z : ℂ) : ℂ := ∑' k : ℕ, (-1) ^ k * z ^ k / ((2 * k)! : ℂ)

/-- `cosRootC (w²) = cos w`. -/
theorem cosRootC_sq (w : ℂ) : cosRootC (w ^ 2) = Complex.cos w := by
  rw [cosRootC, (Complex.hasSum_cos w).tsum_eq.symm]
  refine tsum_congr fun k => ?_
  rw [← pow_mul]

/-- **Zero-free disc.** The entire function `cosRootC` has no zero in `‖z‖ < π²/4`; its first zero
is `π²/4` (`cosRoot_pi_sq_div_four`). -/
theorem cosRootC_ne_zero {z : ℂ} (hz : ‖z‖ < π ^ 2 / 4) : cosRootC z ≠ 0 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) two_pos
  rw [← hw, cosRootC_sq]
  intro h0
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 h0
  have hnorm : ‖w‖ = |2 * (k : ℝ) + 1| * (π / 2) := by
    rw [hk]
    have : ((2 * (k : ℂ) + 1) * π / 2) = (((2 * (k : ℝ) + 1) * (π / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos pi_pos)]
  have hk1 : 1 ≤ |2 * (k : ℝ) + 1| := by
    have : (1 : ℤ) ≤ |2 * k + 1| := by
      rcases le_or_gt 0 k with h | h
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg (by omega)]; omega
    exact_mod_cast this
  have hw2 : π / 2 ≤ ‖w‖ := by
    rw [hnorm]; nlinarith [pi_pos]
  rw [← hw, norm_pow] at hz
  nlinarith [pi_pos]

/-! ## 6. Lower bound for the radius: a holomorphic logarithm on the disc `‖z‖ < π²/4` -/

/-- The complex power series of `cosRootC` at `0`. -/
noncomputable def cosRootCSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun k => ((-1) ^ k / ((2 * k)! : ℂ))

theorem radius_cosRootCSeries : cosRootCSeries.radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => ?_
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (r : ℝ)) fun k => ?_
  rw [cosRootCSeries, FormalMultilinearSeries.ofScalars_norm, norm_div, norm_pow, norm_neg,
    norm_one, one_pow, Complex.norm_natCast]
  have h1 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h2 : (k ! : ℝ) ≤ (2 * k)! := by exact_mod_cast Nat.factorial_le (by omega)
  have hr : (0 : ℝ) ≤ (r : ℝ) ^ k := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc 1 / ((2 * k)! : ℝ) * (r : ℝ) ^ k = (r : ℝ) ^ k / ((2 * k)! : ℝ) := by ring
    _ ≤ (r : ℝ) ^ k / (k ! : ℝ) := div_le_div_of_nonneg_left hr h1 h2

theorem cosRootCSeries_sum : cosRootCSeries.sum = cosRootC := by
  funext z
  change FormalMultilinearSeries.ofScalarsSum _ z = cosRootC z
  rw [FormalMultilinearSeries.ofScalars_sum_eq, cosRootC]
  refine tsum_congr fun k => ?_
  simp only [smul_eq_mul]; ring

/-- `cosRootC` is entire. -/
theorem analyticAt_cosRootC (z : ℂ) : AnalyticAt ℂ cosRootC z := by
  have h := cosRootCSeries.hasFPowerSeriesOnBall (by rw [radius_cosRootCSeries]; simp)
  rw [radius_cosRootCSeries, cosRootCSeries_sum] at h
  exact h.analyticAt_of_mem (by simp)

theorem cosRootC_zero : cosRootC 0 = 1 := by
  simpa using cosRootC_sq 0

/-- On real arguments `cosRootC` is `cosRoot`. -/
theorem cosRootC_ofReal (x : ℝ) : cosRootC x = (cosRoot x : ℂ) := by
  rw [cosRootC, cosRoot, Complex.ofReal_tsum]
  refine tsum_congr fun k => ?_
  push_cast; ring

/-- **Holomorphic logarithm on the disc.** There is `L`, holomorphic on `‖z‖ < π²/4`, with
`L 0 = 0` and `exp ∘ L = cosRootC` there. -/
theorem exists_log_cosRootC :
    ∃ L : ℂ → ℂ, L 0 = 0 ∧ DifferentiableOn ℂ L (Metric.ball 0 (π ^ 2 / 4)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) (π ^ 2 / 4), Complex.exp (L z) = cosRootC z := by
  set B := Metric.ball (0 : ℂ) (π ^ 2 / 4)
  have hne : ∀ z ∈ B, cosRootC z ≠ 0 := fun z hz =>
    cosRootC_ne_zero (by simpa [B, mem_ball_zero_iff] using hz)
  have hC : Differentiable ℂ cosRootC := fun z => (analyticAt_cosRootC z).differentiableAt
  have hC' : Differentiable ℂ (deriv cosRootC) := fun z =>
    (analyticAt_cosRootC z).deriv.differentiableAt
  set f : ℂ → ℂ := fun z => deriv cosRootC z / cosRootC z
  have hf : DifferentiableOn ℂ f B :=
    (hC'.differentiableOn).div hC.differentiableOn hne
  obtain ⟨L, hL0, hL⟩ := (hf.isExactOn_ball).with_val_at 0 0
  have hLd : DifferentiableOn ℂ L B := fun z hz => (hL z hz).differentiableAt.differentiableWithinAt
  refine ⟨L, hL0, hLd, fun z hz => ?_⟩
  set g : ℂ → ℂ := fun w => cosRootC w * Complex.exp (-L w)
  have hg : ∀ w ∈ B, HasDerivAt g 0 w := fun w hw => by
    have h1 := (hC w).hasDerivAt
    have h2 := ((hL w hw).neg).cexp
    have := h1.mul h2
    convert this using 1
    simp only [f]
    field_simp [hne w hw]
    ring
  have hgd : DifferentiableOn ℂ g B := fun w hw => (hg w hw).differentiableAt.differentiableWithinAt
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) _).isPreconnected
    hgd (fun w hw => (hg w hw).deriv) hz (Metric.mem_ball_self (by positivity))
  simp only [g, hL0, neg_zero, Complex.exp_zero, mul_one, cosRootC_zero] at hconst
  calc Complex.exp (L z) = Complex.exp (L z) * (cosRootC z * Complex.exp (-L z)) := by
        rw [hconst, mul_one]
    _ = cosRootC z := by
        rw [mul_comm (cosRootC z), ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
          Complex.exp_zero, one_mul]

/-- On the real segment the holomorphic logarithm is the real logarithm. -/
theorem log_cosRootC_real {L : ℂ → ℂ} (hL0 : L 0 = 0)
    (hLd : DifferentiableOn ℂ L (Metric.ball 0 (π ^ 2 / 4)))
    (hexp : ∀ z ∈ Metric.ball (0 : ℂ) (π ^ 2 / 4), Complex.exp (L z) = cosRootC z)
    {x : ℝ} (hx : |x| < π ^ 2 / 4) : L x = (Real.log (cosRoot x) : ℂ) := by
  set R := π ^ 2 / 4
  have hmem : ∀ y : ℝ, |y| < R → (y : ℂ) ∈ Metric.ball (0 : ℂ) R := fun y hy => by
    simpa [mem_ball_zero_iff, Complex.norm_real] using hy
  have hpos : ∀ y : ℝ, |y| < R → 0 < cosRoot y := fun y hy =>
    cosRoot_pos (lt_of_le_of_lt (le_abs_self y) hy)
  -- real and imaginary parts of `exp (L y) = cosRoot y`
  have hparts : ∀ y : ℝ, |y| < R →
      Real.exp (L y).re * Real.cos (L y).im = cosRoot y ∧
        Real.exp (L y).re * Real.sin (L y).im = 0 := fun y hy => by
    have h := hexp y (hmem y hy)
    rw [cosRootC_ofReal] at h
    refine ⟨?_, ?_⟩
    · have := congrArg Complex.re h; rwa [Complex.exp_re, Complex.ofReal_re] at this
    · have := congrArg Complex.im h; rwa [Complex.exp_im, Complex.ofReal_im] at this
  have hcos : ∀ y : ℝ, |y| < R → 0 < Real.cos (L y).im := fun y hy => by
    have h := (hparts y hy).1
    have := hpos y hy
    exact pos_of_mul_pos_right (h ▸ this) (Real.exp_pos _).le
  have hsin : ∀ y : ℝ, |y| < R → Real.sin (L y).im = 0 := fun y hy =>
    (mul_eq_zero.1 (hparts y hy).2).resolve_left (Real.exp_pos _).ne'
  -- continuity of the imaginary part along the segment
  have hcontOn : ContinuousOn (fun y : ℝ => (L y).im) (Ioo (-R) R) := by
    refine Complex.continuous_im.comp_continuousOn (hLd.continuousOn.comp
      Complex.continuous_ofReal.continuousOn fun y hy => hmem y ?_)
    exact abs_lt.2 hy
  have hbound : |(L x).im| < π := by
    by_contra hge
    push Not at hge
    have hseg : uIcc 0 x ⊆ Ioo (-R) R := by
      intro y hy
      rw [mem_uIcc] at hy
      have := abs_lt.1 hx
      constructor <;> rcases hy with h | h <;> linarith [h.1, h.2]
    have hc := hcontOn.mono hseg
    have h0 : (L ((0 : ℝ) : ℂ)).im = 0 := by simp [hL0]
    rcases le_or_gt 0 (L x).im with hs | hs
    · have hπ : π ∈ uIcc ((L ((0 : ℝ) : ℂ)).im) (L x).im := by
        rw [h0, mem_uIcc]; left; exact ⟨pi_pos.le, by rwa [abs_of_nonneg hs] at hge⟩
      obtain ⟨y, hy, hyv⟩ := intermediate_value_uIcc hc hπ
      have := hcos y (abs_lt.2 (hseg hy))
      simp only at hyv
      rw [hyv, Real.cos_pi] at this; linarith
    · have hπ : -π ∈ uIcc ((L ((0 : ℝ) : ℂ)).im) (L x).im := by
        rw [h0, mem_uIcc]; right
        exact ⟨by rw [abs_of_neg hs] at hge; linarith, by linarith [pi_pos]⟩
      obtain ⟨y, hy, hyv⟩ := intermediate_value_uIcc hc hπ
      have := hcos y (abs_lt.2 (hseg hy))
      simp only at hyv
      rw [hyv, Real.cos_neg, Real.cos_pi] at this; linarith
  have him : (L x).im = 0 := by
    have hs := hsin x hx
    rw [Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [abs_lt.1 hbound])
      (abs_lt.1 hbound).2] at hs
    exact hs
  have hre : (L x).re = Real.log (cosRoot x) := by
    have h := (hparts x hx).1
    rw [him, Real.cos_zero, mul_one] at h
    rw [← h, Real.log_exp]
  apply Complex.ext <;> simp [hre, him]

/-- **The radius of the `x`-expansion of `log cosRoot(x)²` is at least `π²/4`.** There are
coefficients `aₙ` (the Taylor coefficients at `0` of `2 L`) such that `∑ aₙ zⁿ` converges for all
complex `‖z‖ < π²/4` and `∑ aₙ xⁿ = log (cosRoot x ²)` for real `|x| < π²/4`. Together with
`radius_le_threshold` the radius is exactly `π²/4`. -/
theorem log_symbol_series_radius_ge :
    ∃ a : ℕ → ℂ, (∀ z : ℂ, ‖z‖ < π ^ 2 / 4 → Summable fun n => a n * z ^ n) ∧
      ∀ x : ℝ, |x| < π ^ 2 / 4 →
        HasSum (fun n => a n * (x : ℂ) ^ n) (Real.log (cosRoot x ^ 2) : ℂ) := by
  obtain ⟨L, hL0, hLd, hexp⟩ := exists_log_cosRootC
  refine ⟨fun n => 2 * ((n ! : ℂ)⁻¹ * iteratedDeriv n L 0), fun z hz => ?_, fun x hx => ?_⟩
  · have hzB : z ∈ Metric.ball (0 : ℂ) (π ^ 2 / 4) := by simpa [mem_ball_zero_iff] using hz
    have h := Complex.hasSum_taylorSeries_on_ball hLd hzB
    refine ((h.mul_left 2).congr_fun fun n => ?_).summable
    simp only [sub_zero, smul_eq_mul]; ring
  · have hxB : (x : ℂ) ∈ Metric.ball (0 : ℂ) (π ^ 2 / 4) := by
      simpa [mem_ball_zero_iff, Complex.norm_real] using hx
    have h := (Complex.hasSum_taylorSeries_on_ball hLd hxB).mul_left 2
    have hLx := log_cosRootC_real hL0 hLd hexp hx
    have hpos : 0 < cosRoot x := cosRoot_pos (lt_of_le_of_lt (le_abs_self x) hx)
    rw [hLx] at h
    have e : (2 : ℂ) * (Real.log (cosRoot x) : ℂ) = (Real.log (cosRoot x ^ 2) : ℂ) := by
      rw [Real.log_pow]; push_cast; ring
    rw [e] at h
    refine h.congr_fun fun n => ?_
    simp only [sub_zero, smul_eq_mul]; ring

/-- **Radius in `h` is exactly `h*`, lower bound.** For `A = ξ² t > 0` the expansion
`∑ bₙ hⁿ` of `h ↦ log (cosRoot (A h)²)` converges for all `|h| < h* = π²/(4A)` (complex `h`
included) and represents the function on the real interval. -/
theorem log_symbol_h_series_radius_ge {A : ℝ} (hA : 0 < A) :
    ∃ b : ℕ → ℂ, (∀ h : ℂ, ‖h‖ < π ^ 2 / (4 * A) → Summable fun n => b n * h ^ n) ∧
      ∀ h : ℝ, |h| < π ^ 2 / (4 * A) →
        HasSum (fun n => b n * (h : ℂ) ^ n) (Real.log (cosRoot (A * h) ^ 2) : ℂ) := by
  obtain ⟨a, ha1, ha2⟩ := log_symbol_series_radius_ge
  have key : ∀ r : ℝ, 0 ≤ r → (r < π ^ 2 / (4 * A) ↔ A * r < π ^ 2 / 4) := fun r _ => by
    rw [lt_div_iff₀ (by positivity), lt_div_iff₀ (by norm_num)]
    constructor <;> intro H <;> linarith
  refine ⟨fun n => a n * (A : ℂ) ^ n, fun h hh => ?_, fun h hh => ?_⟩
  · have hz : ‖(A : ℂ) * h‖ < π ^ 2 / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
      exact (key _ (norm_nonneg h)).1 hh
    refine (ha1 _ hz).congr fun n => ?_
    rw [mul_pow]; ring
  · have hz : |A * h| < π ^ 2 / 4 := by
      rw [abs_mul, abs_of_pos hA]; exact (key _ (abs_nonneg h)).1 hh
    refine (ha2 _ hz).congr_fun fun n => ?_
    push_cast; rw [mul_pow]; ring

end ChernoffProductNotes.RemizovExtrapolationThreshold
