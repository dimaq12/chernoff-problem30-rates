import Mathlib
import ChernoffProductNotes.RemizovProblem30UCbSemigroup

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false
set_option linter.unusedVariables false

/-!
# The generator of `e^{t(∂² + c)}` on `C²` functions in `UC_b(ℝ)`

`RemizovProblem30UCbSemigroup` constructs, for `‖c‖ ≤ 1`, the semigroup
`heatSGUCb t c : UC_b(ℝ) →L[ℝ] UC_b(ℝ)` (the Dyson series around the heat semigroup) and proves the
semigroup law and strong continuity. This file identifies its strong right derivative at `t = 0` on
`C²_ucb = {f ∈ C²(ℝ) : f, f'' ∈ UC_b(ℝ)}` (boundedness of `f'` is not needed as a hypothesis).

* `integral_heatKernel_mul_id`, `integral_heatKernel_mul_sq`: `∫ z p_t(z) dz = 0`,
  `∫ z² p_t(z) dz = 2t` (through Mathlib's Gaussian law of variance `2t`).
* `exists_taylor_two`: the Lagrange form of the second-order Taylor formula.
* `abs_heat_conv_sub_taylor_le`: for `g ∈ C²` with `|g| ≤ B`, `|g''| ≤ K` and modulus `ε` of `g''`
  at scale `δ`, `|P_t g(x) − g(x) − t g''(x)| ≤ ε t + 4√2 K e^{−δ²/(8t)} t`
  (the far part is controlled by `p_t ≤ √2 e^{−δ²/(8t)} p_{2t}` on `|z| ≥ δ`).
* `exists_duhamel_close`: the Duhamel term `∫_{(0,t]} P_{t−r}((c + 1) u(r)) dr` of the Dyson series
  (`dysonSum_duhamel`) equals `t (c + 1) g + o(t)` uniformly, for `c` uniformly continuous.
* `exists_heatSG_generator_close`: `e^{tL_c} g = g + t (g'' + c g) + o(t)` uniformly, for
  nonnegative `g ∈ C²` with `g, g''` bounded and uniformly continuous.
* `tendsto_heatSGUCb_generator_ucb`: for `‖c‖ ≤ 1`, `c ∈ UC_b(ℝ)` and `f ∈ C²_ucb`,
  `t⁻¹ (heatSGUCb t c f − f) → f'' + c f` in `UC_b(ℝ)` as `t → 0⁺`;
  `tendsto_heatSGUCb_generator_free` is the case `c = 0`.
* `exists_ucb_coeff_not_rate_dense_with_generator`: the dense-set form of the negative answer to
  Remizov's Problem 30 stated for `heatSGUCb`, together with the semigroup law, strong continuity and
  the generator action for the coefficient produced.

## Scope

Every statement about `heatSGUCb t c` here assumes `‖c‖ ≤ 1` (for `‖c‖ > 1` the definition of
`heatSGUCb` falls back to the identity and the statements would have no content). Write `A_c` for the
generator of the `C₀`-semigroup `heatSGUCb · c` on `UC_b(ℝ)`.

Formalized: for `c ∈ UC_b(ℝ)` with `‖c‖ ≤ 1`, the strong right derivative of `heatSGUCb t c` at `0`
on `C²_ucb`, i.e. the inclusion `C²_ucb ⊆ D(A_c)` together with `A_c f = f'' + c f` on `C²_ucb`.

Not formalized: the reverse inclusion `D(A_c) ⊆ C²_ucb`, hence `D(A_c) = C²_ucb`, and the fact that
`C_b^∞(ℝ)` is a core. On paper this is short: `(λ - ∂²)⁻¹ h = (2√λ)⁻¹ e^{-√λ|·|} * h` maps `UC_b(ℝ)`
onto `C²_ucb` with norm `1/λ`, so for `λ > 1` the operator `λ - ∂² - c` maps `C²_ucb` onto `UC_b(ℝ)`;
since `λ - A_c` is injective for `λ` above the growth bound `1`, the inclusion proved here forces
equality of the domains. Mollification shows that `C_b^∞(ℝ)` is a core. These facts are not used by
the results of this file.
-/

namespace RemizovProblem30Generator

open MeasureTheory Filter Topology Set BoundedContinuousFunction ProbabilityTheory
open scoped ENNReal NNReal
open RemizovProblem30HeatInputs RemizovProblem30SemigroupLaw RemizovProblem30UCbSemigroup

/-! ## Moments of the heat kernel -/

section Moments

lemma heatKernel_eq_gaussianPDFReal {t : ℝ} (ht : 0 < t) (z : ℝ) :
    heatKernel t z = gaussianPDFReal 0 (Real.toNNReal (2 * t)) z := by
  rw [← heatKernel_sub_eq_gaussianPDFReal ht 0 z, zero_sub, heatKernel_neg]

lemma integrable_heatKernel {t : ℝ} (ht : 0 < t) : Integrable (heatKernel t) := by
  rw [show heatKernel t = gaussianPDFReal 0 (Real.toNNReal (2 * t)) from
    funext (heatKernel_eq_gaussianPDFReal ht)]
  exact integrable_gaussianPDFReal 0 _

lemma integrable_gauss_iff {t : ℝ} (ht : 0 < t) {g : ℝ → ℝ} :
    Integrable g (gaussianReal 0 (Real.toNNReal (2 * t)))
      ↔ Integrable (fun z => heatKernel t z * g z) := by
  rw [gaussianReal_of_var_ne_zero _ (gaussVar_ne_zero ht),
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp_rw [toReal_gaussianPDF, smul_eq_mul, heatKernel_eq_gaussianPDFReal ht]

lemma integrable_heatKernel_mul_id {t : ℝ} (ht : 0 < t) :
    Integrable (fun z => heatKernel t z * z) :=
  (integrable_gauss_iff ht (g := id)).mp
    (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))

lemma integrable_heatKernel_mul_sq {t : ℝ} (ht : 0 < t) :
    Integrable (fun z => heatKernel t z * z ^ 2) :=
  (integrable_gauss_iff ht (g := fun z => z ^ 2)).mp
    (memLp_id_gaussianReal 2).integrable_sq

/-- `∫ z p_t(z) dz = 0`. -/
theorem integral_heatKernel_mul_id {t : ℝ} (ht : 0 < t) : ∫ z, heatKernel t z * z = 0 := by
  have h := integral_id_gaussianReal (μ := 0) (v := Real.toNNReal (2 * t))
  rw [integral_gaussianReal_eq_integral_smul (gaussVar_ne_zero ht)] at h
  simp only [smul_eq_mul] at h
  simp_rw [heatKernel_eq_gaussianPDFReal ht]
  exact h

/-- `∫ z² p_t(z) dz = 2t` (the variance of the heat kernel). -/
theorem integral_heatKernel_mul_sq {t : ℝ} (ht : 0 < t) : ∫ z, heatKernel t z * z ^ 2 = 2 * t := by
  have h := variance_id_gaussianReal (μ := 0) (v := Real.toNNReal (2 * t))
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simp only [id] at h
  rw [integral_id_gaussianReal, integral_gaussianReal_eq_integral_smul (gaussVar_ne_zero ht)] at h
  simp only [smul_eq_mul, sub_zero] at h
  simp_rw [heatKernel_eq_gaussianPDFReal ht]
  rw [h, Real.coe_toNNReal _ (by positivity)]

end Moments

/-! ## Second-order Taylor formula -/

section Taylor

/-- Lagrange form of the second-order Taylor formula for `g ∈ C²(ℝ)`. -/
theorem exists_taylor_two {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (a b : ℝ) :
    ∃ ξ, |ξ - a| ≤ |b - a| ∧
      g b - g a - deriv g a * (b - a) = iteratedDeriv 2 g ξ * (b - a) ^ 2 / 2 := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨a, by simp, by simp⟩
  obtain ⟨ξ, hξ, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hab
    (hg.contDiffOn.of_le (by norm_num))
  refine ⟨ξ, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hab with h' | h'
    · rw [uIoo_of_lt h'] at hξ
      rw [abs_of_nonneg (by linarith [hξ.1]), abs_of_nonneg (by linarith)]
      linarith [hξ.2]
    · rw [uIoo_of_gt h'] at hξ
      rw [abs_of_nonpos (by linarith [hξ.2]), abs_of_nonpos (by linarith)]
      linarith [hξ.1]
  · have hd : derivWithin g (uIcc a b) a = deriv g a :=
      ((hg.differentiable (by norm_num)) a).derivWithin
        (uniqueDiffOn_uIcc hab a left_mem_uIcc)
    rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hd] at h
    simp only [Nat.factorial, Nat.cast_one, CharP.cast_eq_zero, zero_add, mul_one, inv_one,
      pow_one, one_mul, smul_eq_mul] at h
    have h2 : ((Nat.succ 1 * Nat.succ 0 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2] at h
    linarith

end Taylor

/-! ## The free heat semigroup on `C²` data -/

section Free

lemma integral_heatKernel' {t : ℝ} (ht : 0 < t) : ∫ z, heatKernel t z = 1 := by
  rw [show heatKernel t = gaussianPDFReal 0 (Real.toNNReal (2 * t)) from
    funext (heatKernel_eq_gaussianPDFReal ht)]
  exact integral_gaussianPDFReal_eq_one 0 (gaussVar_ne_zero ht)

/-- **Second-order expansion of the heat semigroup.** For `g ∈ C²(ℝ)` with `|g| ≤ B`,
`|g''| ≤ K` and `|a − b| < δ → |g''(a) − g''(b)| ≤ ε`, and `t > 0`:
`|P_t g(x) − g(x) − t g''(x)| ≤ ε t + 4√2 K e^{−δ²/(8t)} t`. -/
theorem abs_heat_conv_sub_taylor_le {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {B K δ ε : ℝ}
    (hgB : ∀ y, |g y| ≤ B) (hK : ∀ y, |iteratedDeriv 2 g y| ≤ K) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hmod : ∀ a b, |a - b| < δ → |iteratedDeriv 2 g a - iteratedDeriv 2 g b| ≤ ε)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |(∫ y, heatKernel t (x - y) * g y) - g x - t * iteratedDeriv 2 g x|
      ≤ ε * t + 4 * Real.sqrt 2 * K * Real.exp (-δ ^ 2 / (8 * t)) * t := by
  set g2 := iteratedDeriv 2 g with hg2
  set D := deriv g x with hD
  set e := Real.exp (-δ ^ 2 / (8 * t)) with he
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have ht2 : 0 < 2 * t := by positivity
  have hcv : ∫ y, heatKernel t (x - y) * g y = ∫ z, heatKernel t z * g (x - z) := by
    rw [← integral_sub_left_eq_self (fun y => heatKernel t (x - y) * g y) volume x]
    simp only [sub_sub_cancel]
  have I0 : Integrable (fun z => heatKernel t z * g (x - z)) :=
    (integrable_heatKernel ht).mul_bdd
      (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hgB _)
  have I1 : Integrable (fun z => heatKernel t z * g x) := (integrable_heatKernel ht).mul_const _
  have I2 : Integrable (fun z => D * (heatKernel t z * z)) :=
    (integrable_heatKernel_mul_id ht).const_mul _
  have I3 : Integrable (fun z => g2 x / 2 * (heatKernel t z * z ^ 2)) :=
    (integrable_heatKernel_mul_sq ht).const_mul _
  set R : ℝ → ℝ := fun z => g (x - z) - g x + D * z - g2 x * z ^ 2 / 2 with hR
  have hint : ∫ z, heatKernel t z * R z
      = (∫ y, heatKernel t (x - y) * g y) - g x - t * g2 x := by
    have : (fun z => heatKernel t z * R z) = fun z => heatKernel t z * g (x - z)
        - heatKernel t z * g x + D * (heatKernel t z * z) - g2 x / 2 * (heatKernel t z * z ^ 2) := by
      funext z; simp only [hR]; ring
    have I01 : Integrable (fun z => heatKernel t z * g (x - z) - heatKernel t z * g x) :=
      I0.sub I1
    have I012 : Integrable (fun z => heatKernel t z * g (x - z) - heatKernel t z * g x
        + D * (heatKernel t z * z)) := I01.add I2
    rw [this, integral_sub I012 I3, integral_add I01 I2, integral_sub I0 I1, integral_mul_const, integral_const_mul, integral_const_mul,
      integral_heatKernel' ht, integral_heatKernel_mul_id ht, integral_heatKernel_mul_sq ht, hcv]
    ring
  have hpt : ∀ z, ‖heatKernel t z * R z‖
      ≤ ε / 2 * (heatKernel t z * z ^ 2)
        + K * Real.sqrt 2 * e * (heatKernel (2 * t) z * z ^ 2) := by
    intro z
    obtain ⟨ξ, hξ, hT⟩ := exists_taylor_two hg x (x - z)
    have hRz : R z = (g2 ξ - g2 x) * z ^ 2 / 2 := by
      simp only [hR]
      have h' : x - z - x = -z := by ring
      rw [h'] at hT
      linear_combination hT
    have hp0 := heatKernel_nonneg t z
    have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
    have hfar0 : 0 ≤ K * Real.sqrt 2 * e * (heatKernel (2 * t) z * z ^ 2) := by
      have := heatKernel_nonneg (2 * t) z
      positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp0, hRz, abs_div, abs_mul, abs_of_nonneg hz2,
      abs_two]
    have hxz : |ξ - x| ≤ |z| := by
      rw [show x - z - x = -z by ring, abs_neg] at hξ; exact hξ
    by_cases hzδ : |z| < δ
    · have h1 : |g2 ξ - g2 x| ≤ ε := hmod ξ x (lt_of_le_of_lt hxz hzδ)
      have : heatKernel t z * (|g2 ξ - g2 x| * z ^ 2 / 2) ≤ ε / 2 * (heatKernel t z * z ^ 2) := by
        have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hp0 hz2)
        nlinarith
      linarith
    · have h1 : |g2 ξ - g2 x| ≤ 2 * K := by
        have := abs_sub (g2 ξ) (g2 x)
        linarith [hK ξ, hK x]
      have hfar := heatKernel_le_far ht hδ.le (not_lt.mp hzδ)
      have h2 : heatKernel t z * (|g2 ξ - g2 x| * z ^ 2 / 2) ≤ heatKernel t z * (K * z ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hp0
        nlinarith
      have h3 : heatKernel t z * (K * z ^ 2)
          ≤ Real.sqrt 2 * e * heatKernel (2 * t) z * (K * z ^ 2) :=
        mul_le_mul_of_nonneg_right hfar (by positivity)
      have h4 : 0 ≤ ε / 2 * (heatKernel t z * z ^ 2) := by positivity
      nlinarith
  have Isum : Integrable (fun z => ε / 2 * (heatKernel t z * z ^ 2)
      + K * Real.sqrt 2 * e * (heatKernel (2 * t) z * z ^ 2)) :=
    ((integrable_heatKernel_mul_sq ht).const_mul (ε / 2)).add
      ((integrable_heatKernel_mul_sq ht2).const_mul (K * Real.sqrt 2 * e))
  have hbound := norm_integral_le_of_norm_le Isum (ae_of_all _ hpt)
  rw [integral_add ((integrable_heatKernel_mul_sq ht).const_mul (ε / 2))
      ((integrable_heatKernel_mul_sq ht2).const_mul (K * Real.sqrt 2 * e)),
    integral_const_mul, integral_const_mul, integral_heatKernel_mul_sq ht,
    integral_heatKernel_mul_sq ht2, Real.norm_eq_abs, hint] at hbound
  linarith

end Free

/-! ## Uniform small-time approximation -/

section Approx

lemma modulus_of_uniformContinuous {g : ℝ → ℝ} (hg : UniformContinuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y, |x - y| < δ → |g x - g y| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hg ε hε
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  have := h (a := x) (b := y) (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at this
  exact this.le

/-- The heat semigroup is uniformly close to the identity on bounded uniformly continuous data. -/
theorem exists_heat_conv_close {g : ℝ → ℝ} {B : ℝ} (hg0 : ∀ y, 0 ≤ g y) (hgB : ∀ y, g y ≤ B)
    (hgu : UniformContinuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ s, 0 < s → s < τ → ∀ x,
      |(∫⁻ y, hk s (x - y) * ENNReal.ofReal (g y)).toReal - g x| ≤ ε := by
  obtain ⟨δ, hδ, hmod⟩ := modulus_of_uniformContinuous hgu (half_pos hε)
  have hlim := (tendsto_exp_neg_div_nhdsGT hδ).const_mul (B * Real.sqrt 2)
  rw [mul_zero] at hlim
  obtain ⟨τ, hτ, hτη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (ε / 2) (half_pos hε)
  refine ⟨τ, hτ, fun s hs hsτ x => ?_⟩
  have hη := hτη (show s ∈ Ioi 0 from hs) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; exact hsτ)
  rw [Real.dist_eq, sub_zero] at hη
  have h1 := (abs_lt.mp hη).2
  have h := abs_heat_conv_sub_le hg0 hgB hδ (half_pos hε).le hmod hs x
  linarith

/-- The Dyson series is uniformly close to its datum at small times. -/
theorem exists_dysonSum_close {V : ℝ → ℝ≥0∞} (hV2 : ∀ y, V y ≤ 2) {g : ℝ → ℝ} {B : ℝ}
    (hg0 : ∀ y, 0 ≤ g y) (hgB : ∀ y, g y ≤ B) (hgu : UniformContinuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ r, 0 < r → r < τ → ∀ y,
      |(dysonSum V (fun y => ENNReal.ofReal (g y)) r y).toReal - g y| ≤ ε := by
  obtain ⟨δ, hδ, hmod⟩ := modulus_of_uniformContinuous hgu (half_pos hε)
  have h2 : Tendsto (fun t : ℝ => Real.exp (2 * t) - 1) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => Real.exp (2 * t) - 1) (𝓝 0) (𝓝 (Real.exp (2 * 0) - 1)) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hlim := ((tendsto_exp_neg_div_nhdsGT hδ).const_mul (B * Real.sqrt 2)).add (h2.const_mul B)
  rw [mul_zero, mul_zero, add_zero] at hlim
  obtain ⟨τ, hτ, hτη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (ε / 2) (half_pos hε)
  refine ⟨τ, hτ, fun r hr hrτ y => ?_⟩
  have hη := hτη (show r ∈ Ioi 0 from hr) (by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact hrτ)
  rw [Real.dist_eq, sub_zero] at hη
  have h1 := (abs_lt.mp hη).2
  have h := abs_dysonSum_toReal_sub_le hV2 hg0 hgB hδ (half_pos hε).le hmod hr y
  linarith

/-- A product of bounded uniformly continuous functions is uniformly continuous. -/
theorem uniformContinuous_mul_of_bounded {a b : ℝ → ℝ} {A C : ℝ} (ha : UniformContinuous a)
    (hb : UniformContinuous b) (haA : ∀ y, |a y| ≤ A) (hbC : ∀ y, |b y| ≤ C) :
    UniformContinuous fun y => a y * b y := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (haA 0)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbC 0)
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hη : 0 < ε / (A + C + 1) := by positivity
  obtain ⟨δa, hδa, ha'⟩ := Metric.uniformContinuous_iff.mp ha _ hη
  obtain ⟨δb, hδb, hb'⟩ := Metric.uniformContinuous_iff.mp hb _ hη
  refine ⟨min δa δb, lt_min hδa hδb, fun {x y} hxy => ?_⟩
  have h1 := ha' (lt_of_lt_of_le hxy (min_le_left _ _))
  have h2 := hb' (lt_of_lt_of_le hxy (min_le_right _ _))
  rw [Real.dist_eq] at h1 h2 ⊢
  have key : a x * b x - a y * b y = a x * (b x - b y) + b y * (a x - a y) := by ring
  rw [key]
  calc |a x * (b x - b y) + b y * (a x - a y)|
      ≤ |a x| * |b x - b y| + |b y| * |a x - a y| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ A * (ε / (A + C + 1)) + C * (ε / (A + C + 1)) := by
        gcongr
        · exact haA x
        · exact hbC y
    _ = (A + C) / (A + C + 1) * ε := by ring
    _ < ε := by
        have : (A + C) / (A + C + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        nlinarith

end Approx

/-! ## The Duhamel term -/

section DuhamelTerm

/-- **The Duhamel term is `t (c + 1) g + o(t)` uniformly.** For `‖c‖ ≤ 1` with `c` uniformly
continuous and `0 ≤ g ≤ B` uniformly continuous,
`∫_{(0,t]} P_{t−r}((c + 1) e^{r(∂² + c + 1)} g)(x) dr = t (c(x) + 1) g(x) + o(t)` uniformly in `x`. -/
theorem exists_duhamel_close {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) (hcu : UniformContinuous (c : ℝ → ℝ))
    {g : ℝ → ℝ} {B : ℝ} (hg0 : ∀ y, 0 ≤ g y) (hgB : ∀ y, g y ≤ B) (hgu : UniformContinuous g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ t, 0 < t → t < τ → ∀ x,
      |(∫⁻ r in Ioc 0 t, ∫⁻ y, hk (t - r) (x - y) * (shiftedPot c y
          * dysonSum (shiftedPot c) (fun y => ENNReal.ofReal (g y)) r y)).toReal
        - t * ((c x + 1) * g x)| ≤ ε * t := by
  set V := shiftedPot c with hVdef
  set G : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (g y) with hGdef
  set W : ℝ → ℝ := fun y => (c y + 1) * g y with hWdef
  have hB0 : 0 ≤ B := (hg0 0).trans (hgB 0)
  have hc1 : ∀ y, 0 ≤ c y + 1 ∧ c y + 1 ≤ 2 := fun y => by
    have := abs_le.mp ((abs_apply_le_norm c y).trans hc)
    constructor <;> linarith [this.1, this.2]
  have hW0 : ∀ y, 0 ≤ W y := fun y => mul_nonneg (hc1 y).1 (hg0 y)
  have hWB : ∀ y, W y ≤ 2 * B := fun y =>
    mul_le_mul (hc1 y).2 (hgB y) (hg0 y) (by norm_num)
  have hWu : UniformContinuous W :=
    uniformContinuous_mul_of_bounded (hcu.add uniformContinuous_const) hgu
      (A := 2) (C := B) (fun y => by rw [abs_of_nonneg (hc1 y).1]; exact (hc1 y).2)
      (fun y => by rw [abs_of_nonneg (hg0 y)]; exact hgB y)
  obtain ⟨τ₁, hτ₁, h₁⟩ := exists_dysonSum_close (shiftedPot_le_two hc) hg0 hgB hgu
    (show 0 < ε / 4 by positivity)
  obtain ⟨τ₂, hτ₂, h₂⟩ := exists_heat_conv_close hW0 hWB hWu (show 0 < ε / 2 by positivity)
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, fun t ht htτ x => ?_⟩
  have hin : ∀ r ∈ Ioo 0 t,
      (∫⁻ y, hk (t - r) (x - y) * (V y * dysonSum V G r y)) ≤ ENNReal.ofReal (W x + ε) ∧
      ENNReal.ofReal (W x) ≤ (∫⁻ y, hk (t - r) (x - y) * (V y * dysonSum V G r y))
        + ENNReal.ofReal ε := by
    intro r hr
    set s := t - r with hsdef
    have hs : 0 < s := by rw [hsdef]; linarith [hr.2]
    have hsτ : s < τ₂ := by
      rw [hsdef]; linarith [hr.1, lt_of_lt_of_le htτ (min_le_right τ₁ τ₂)]
    have hrτ : r < τ₁ := by linarith [hr.2, lt_of_lt_of_le htτ (min_le_left τ₁ τ₂)]
    have hu : ∀ y, |(dysonSum V G r y).toReal - g y| ≤ ε / 4 := h₁ r hr.1 hrτ
    have hfin : ∀ y, dysonSum V G r y ≠ ⊤ := fun y =>
      dysonSum_ne_top (M := B) hB0 (shiftedPot_le_two hc)
        (fun y => ENNReal.ofReal_le_ofReal (hgB y)) hr.1.le y
    have hVu : ∀ y, V y * dysonSum V G r y
        = ENNReal.ofReal ((c y + 1) * (dysonSum V G r y).toReal) := fun y => by
      rw [ENNReal.ofReal_mul (hc1 y).1, ENNReal.ofReal_toReal (hfin y)]
      rfl
    have hup : ∀ y, V y * dysonSum V G r y ≤ ENNReal.ofReal (W y) + ENNReal.ofReal (ε / 2) := by
      intro y
      rw [hVu, ← ENNReal.ofReal_add (hW0 y) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h1 := (abs_le.mp (hu y)).2
      have h2 : (c y + 1) * (dysonSum V G r y).toReal ≤ (c y + 1) * (g y + ε / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (hc1 y).1
      have h3 : (c y + 1) * (ε / 4) ≤ 2 * (ε / 4) :=
        mul_le_mul_of_nonneg_right (hc1 y).2 (by positivity)
      simp only [hWdef]
      nlinarith
    have hlow : ∀ y, ENNReal.ofReal (W y) ≤ V y * dysonSum V G r y + ENNReal.ofReal (ε / 2) := by
      intro y
      rw [hVu, ← ENNReal.ofReal_add (mul_nonneg (hc1 y).1 ENNReal.toReal_nonneg) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h1 := (abs_le.mp (hu y)).1
      have h2 : (c y + 1) * (g y - ε / 4) ≤ (c y + 1) * (dysonSum V G r y).toReal :=
        mul_le_mul_of_nonneg_left (by linarith) (hc1 y).1
      have h3 : (c y + 1) * (ε / 4) ≤ 2 * (ε / 4) :=
        mul_le_mul_of_nonneg_right (hc1 y).2 (by positivity)
      simp only [hWdef]
      nlinarith
    set I := ∫⁻ y, hk s (x - y) * ENNReal.ofReal (W y) with hIdef
    have hIfin : I ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (heat_le s x fun y => ENNReal.ofReal_le_ofReal (hWB y))
    have hIc : |I.toReal - W x| ≤ ε / 2 := h₂ s hs hsτ x
    have e1 : (∫⁻ y, hk s (x - y) * (V y * dysonSum V G r y)) ≤ I + ENNReal.ofReal (ε / 2) :=
      calc (∫⁻ y, hk s (x - y) * (V y * dysonSum V G r y))
          ≤ ∫⁻ y, (hk s (x - y) * ENNReal.ofReal (W y) + hk s (x - y) * ENNReal.ofReal (ε / 2)) :=
            lintegral_mono fun y => by rw [← mul_add]; gcongr; exact hup y
        _ = I + ENNReal.ofReal (ε / 2) := by
            rw [lintegral_add_right _ ((measurable_hk_sub s x).mul_const _),
              lintegral_mul_const _ (measurable_hk_sub s x), lintegral_hk hs x, one_mul]
    have e2 : I ≤ (∫⁻ y, hk s (x - y) * (V y * dysonSum V G r y)) + ENNReal.ofReal (ε / 2) :=
      calc I ≤ ∫⁻ y, (hk s (x - y) * (V y * dysonSum V G r y)
            + hk s (x - y) * ENNReal.ofReal (ε / 2)) :=
            lintegral_mono fun y => by rw [← mul_add]; gcongr; exact hlow y
        _ = _ := by
            rw [lintegral_add_right _ ((measurable_hk_sub s x).mul_const _),
              lintegral_mul_const _ (measurable_hk_sub s x), lintegral_hk hs x, one_mul]
    have hI1 : I ≤ ENNReal.ofReal (W x + ε / 2) := by
      rw [← ENNReal.ofReal_toReal hIfin]
      exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hIc).1, (abs_le.mp hIc).2])
    have hI2 : ENNReal.ofReal (W x) ≤ I + ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_toReal hIfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hIc).1, (abs_le.mp hIc).2])
    have hsplit : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    constructor
    · calc (∫⁻ y, hk s (x - y) * (V y * dysonSum V G r y))
          ≤ I + ENNReal.ofReal (ε / 2) := e1
        _ ≤ ENNReal.ofReal (W x + ε / 2) + ENNReal.ofReal (ε / 2) := by gcongr
        _ = ENNReal.ofReal (W x + ε) := by
            rw [← ENNReal.ofReal_add (by linarith [hW0 x]) (by positivity)]; ring_nf
    · calc ENNReal.ofReal (W x) ≤ I + ENNReal.ofReal (ε / 2) := hI2
        _ ≤ (∫⁻ y, hk s (x - y) * (V y * dysonSum V G r y)) + ENNReal.ofReal (ε / 2)
            + ENNReal.ofReal (ε / 2) := by gcongr
        _ = _ := by rw [add_assoc, ← hsplit]
  set J := ∫⁻ r in Ioc 0 t, ∫⁻ y, hk (t - r) (x - y) * (V y * dysonSum V G r y) with hJdef
  have hJ : J = ∫⁻ r in Ioo 0 t, ∫⁻ y, hk (t - r) (x - y) * (V y * dysonSum V G r y) :=
    (setLIntegral_congr Ioo_ae_eq_Ioc).symm
  have hJ1 : J ≤ ENNReal.ofReal ((W x + ε) * t) := by
    rw [hJ]
    calc (∫⁻ r in Ioo 0 t, ∫⁻ y, hk (t - r) (x - y) * (V y * dysonSum V G r y))
        ≤ ∫⁻ r in Ioo 0 t, ENNReal.ofReal (W x + ε) :=
          setLIntegral_mono' measurableSet_Ioo fun r hr => (hin r hr).1
      _ = ENNReal.ofReal ((W x + ε) * t) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
            ← ENNReal.ofReal_mul (by linarith [hW0 x])]
  have hJ2 : ENNReal.ofReal (W x * t) ≤ J + ENNReal.ofReal (ε * t) := by
    rw [hJ]
    calc ENNReal.ofReal (W x * t) = ∫⁻ r in Ioo 0 t, ENNReal.ofReal (W x) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (hW0 x)]
      _ ≤ ∫⁻ r in Ioo 0 t, ((∫⁻ y, hk (t - r) (x - y) * (V y * dysonSum V G r y))
            + ENNReal.ofReal ε) :=
          setLIntegral_mono' measurableSet_Ioo fun r hr => (hin r hr).2
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo,
            sub_zero, ← ENNReal.ofReal_mul hε.le]
  have hJfin : J ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hJ1
  have u1 : J.toReal ≤ (W x + ε) * t :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by linarith [hW0 x]) ht.le) hJ1
  have u2 := toReal_le_add_of_le (mul_nonneg hε.le ht.le) hJfin hJ2
  rw [ENNReal.toReal_ofReal (mul_nonneg (hW0 x) ht.le)] at u2
  have hWx : (c x + 1) * g x = W x := rfl
  rw [hWx, abs_le]
  constructor <;> nlinarith

end DuhamelTerm

/-! ## The generator on nonnegative `C²` data -/

section HeatSGGenerator

/-- **The right derivative of `e^{tL_c}` at `t = 0` on nonnegative `C²` data.** For `‖c‖ ≤ 1`
with `c` uniformly continuous and `g ∈ C²(ℝ)` with `0 ≤ g ≤ B`, `g` uniformly continuous,
`|g''| ≤ K` and `g''` uniformly continuous:
`|e^{tL_c} g(x) − g(x) − t (g''(x) + c(x) g(x))| ≤ ε t` for all small `t > 0`, uniformly in `x`. -/
theorem exists_heatSG_generator_close {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1)
    (hcu : UniformContinuous (c : ℝ → ℝ)) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {B K : ℝ}
    (hg0 : ∀ y, 0 ≤ g y) (hgB : ∀ y, g y ≤ B) (hgu : UniformContinuous g)
    (hK : ∀ y, |iteratedDeriv 2 g y| ≤ K) (hg2u : UniformContinuous (iteratedDeriv 2 g))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ t, 0 < t → t < τ → ∀ x,
      |heatSG t g c x - g x - t * (iteratedDeriv 2 g x + c x * g x)| ≤ ε * t := by
  set g2 := iteratedDeriv 2 g with hg2
  have hB0 : 0 ≤ B := (hg0 0).trans (hgB 0)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hgB' : ∀ y, |g y| ≤ B := fun y => by rw [abs_of_nonneg (hg0 y)]; exact hgB y
  have hgm : Measurable g := hgu.continuous.measurable
  obtain ⟨δ, hδ, hmod⟩ := modulus_of_uniformContinuous hg2u (show 0 < ε / 4 by positivity)
  obtain ⟨τ₁, hτ₁, h₁⟩ := exists_duhamel_close hc hcu hg0 hgB hgu (show 0 < ε / 4 by positivity)
  have hlin : Tendsto (fun t : ℝ => t * (2 * B + K)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t * (2 * B + K)) (𝓝 0) (𝓝 (0 * (2 * B + K))) :=
      (continuous_id.mul continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hlim := ((tendsto_exp_neg_div_nhdsGT hδ).const_mul (4 * Real.sqrt 2 * K)).add hlin
  rw [mul_zero, add_zero] at hlim
  obtain ⟨τ₂, hτ₂, h₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (ε / 2) (by positivity)
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, fun t ht htτ x => ?_⟩
  have htτ₁ : t < τ₁ := lt_of_lt_of_le htτ (min_le_left _ _)
  have htτ₂ : t < τ₂ := lt_of_lt_of_le htτ (min_le_right _ _)
  have hη := h₂ (show t ∈ Ioi 0 from ht) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact htτ₂)
  rw [Real.dist_eq, sub_zero] at hη
  have hη' := (abs_lt.mp hη).2
  set e := Real.exp (-δ ^ 2 / (8 * t)) with he
  -- Duhamel decomposition of the Dyson series
  have hdu := dysonSum_duhamel (f := fun y => ENNReal.ofReal (g y)) (measurable_shiftedPot c)
    (ENNReal.measurable_ofReal.comp hgm) t x
  set A0 := ∫⁻ y, hk t (x - y) * ENNReal.ofReal (g y) with hA0def
  set J := ∫⁻ r in Ioc 0 t, ∫⁻ y, hk (t - r) (x - y) * (shiftedPot c y
    * dysonSum (shiftedPot c) (fun y => ENNReal.ofReal (g y)) r y) with hJdef
  have hDfin : dysonSum (shiftedPot c) (fun y => ENNReal.ofReal (g y)) t x ≠ ⊤ :=
    dysonSum_ne_top (M := B) hB0 (shiftedPot_le_two hc)
      (fun y => ENNReal.ofReal_le_ofReal (hgB y)) ht.le x
  have hA0fin : A0 ≠ ⊤ := ne_top_of_le_ne_top hDfin (hdu ▸ le_self_add)
  have hJfin : J ≠ ⊤ := ne_top_of_le_ne_top hDfin (hdu ▸ le_add_self)
  have hheat : heatSG t g c x = Real.exp (-t) * (A0.toReal + J.toReal) := by
    unfold heatSG
    rw [hdu, ENNReal.toReal_add hA0fin hJfin]
  have hmeas : Measurable fun y => heatKernel t (x - y) * g y :=
    ((continuous_heatKernel t).comp (continuous_const.sub continuous_id)).measurable.mul hgm
  have hA0 : A0.toReal = ∫ y, heatKernel t (x - y) * g y := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y => mul_nonneg (heatKernel_nonneg _ _) (hg0 y))
      hmeas.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun y => ?_
    rw [hk, ENNReal.ofReal_mul (heatKernel_nonneg _ _)]
  have F := abs_heat_conv_sub_taylor_le hg hgB' hK hδ (by positivity) hmod ht x
  have Dt := h₁ t ht htτ₁ x
  rw [← hJdef] at Dt
  set P := ∫ y, heatKernel t (x - y) * g y with hPdef
  set Jr := J.toReal with hJr
  set E := Real.exp (-t) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hEl : 1 - t ≤ E := by have := Real.add_one_le_exp (-t); linarith
  have hEt : E * (1 + t) ≤ 1 := by
    have h1 := Real.add_one_le_exp t
    have h2 : E * Real.exp t = 1 := by rw [hE, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith
  have hq1 : |E * (1 + t) - 1| ≤ t ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hq2 : |E - 1| ≤ t := by rw [abs_le]; constructor <;> linarith
  have hcx : |c x| ≤ 1 := (abs_apply_le_norm c x).trans hc
  have e1 : |E * (P - g x - t * g2 x)| ≤ ε / 4 * t + 4 * Real.sqrt 2 * K * e * t := by
    rw [abs_mul, abs_of_pos hE0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hE1).trans F
  have e2 : |E * (Jr - t * ((c x + 1) * g x))| ≤ ε / 4 * t := by
    rw [abs_mul, abs_of_pos hE0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hE1).trans Dt
  have e3 : |g x * (E * (1 + t) - 1) + t * g2 x * (E - 1) + t * (c x * g x) * (E - 1)|
      ≤ t ^ 2 * (2 * B + K) := by
    have a1 : |g x * (E * (1 + t) - 1)| ≤ B * t ^ 2 := by
      rw [abs_mul]; exact mul_le_mul (hgB' x) hq1 (abs_nonneg _) hB0
    have a2 : |t * g2 x * (E - 1)| ≤ t * K * t := by
      rw [abs_mul, abs_mul, abs_of_pos ht]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hK x) ht.le) hq2 (abs_nonneg _)
        (mul_nonneg ht.le hK0)
    have a3 : |t * (c x * g x) * (E - 1)| ≤ t * B * t := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos ht]
      have : |c x| * |g x| ≤ B := by
        calc |c x| * |g x| ≤ 1 * B := mul_le_mul hcx (hgB' x) (abs_nonneg _) zero_le_one
          _ = B := one_mul B
      exact mul_le_mul (mul_le_mul_of_nonneg_left this ht.le) hq2 (abs_nonneg _)
        (mul_nonneg ht.le hB0)
    calc _ ≤ |g x * (E * (1 + t) - 1) + t * g2 x * (E - 1)| + |t * (c x * g x) * (E - 1)| :=
          abs_add_le _ _
      _ ≤ |g x * (E * (1 + t) - 1)| + |t * g2 x * (E - 1)| + |t * (c x * g x) * (E - 1)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ B * t ^ 2 + t * K * t + t * B * t := by gcongr
      _ = t ^ 2 * (2 * B + K) := by ring
  have hid : heatSG t g c x - g x - t * (g2 x + c x * g x)
      = E * (P - g x - t * g2 x) + E * (Jr - t * ((c x + 1) * g x))
        + (g x * (E * (1 + t) - 1) + t * g2 x * (E - 1) + t * (c x * g x) * (E - 1)) := by
    rw [hheat, hA0]; ring
  rw [hid]
  have htail : 4 * Real.sqrt 2 * K * e + t * (2 * B + K) < ε / 2 := hη'
  calc _ ≤ |E * (P - g x - t * g2 x) + E * (Jr - t * ((c x + 1) * g x))|
        + |g x * (E * (1 + t) - 1) + t * g2 x * (E - 1) + t * (c x * g x) * (E - 1)| :=
        abs_add_le _ _
    _ ≤ |E * (P - g x - t * g2 x)| + |E * (Jr - t * ((c x + 1) * g x))|
        + |g x * (E * (1 + t) - 1) + t * g2 x * (E - 1) + t * (c x * g x) * (E - 1)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ (ε / 4 * t + 4 * Real.sqrt 2 * K * e * t) + ε / 4 * t + t ^ 2 * (2 * B + K) := by
        gcongr
    _ = t * (ε / 2 + (4 * Real.sqrt 2 * K * e + t * (2 * B + K))) := by ring
    _ ≤ t * (ε / 2 + ε / 2) := by gcongr
    _ = ε * t := by ring

end HeatSGGenerator

/-! ## The generator on `UC_b(ℝ)` -/

section UCbGenerator

/-- `UC_b(ℝ)` is closed under pointwise multiplication. -/
theorem mul_mem_ucb {c f : ℝ →ᵇ ℝ} (hc : c ∈ ucb) (hf : f ∈ ucb) : c * f ∈ ucb := by
  rw [mem_ucb] at hc hf ⊢
  rw [FunLike.coe_mul]
  exact uniformContinuous_mul_of_bounded hc hf (abs_apply_le_norm c) (abs_apply_le_norm f)

/-- **The strong derivative of `e^{tL_c}` at `t = 0` on `C²_ucb`.** Let `‖c‖ ≤ 1`, `c ∈ UC_b(ℝ)`,
and let `f ∈ UC_b(ℝ)` be of class `C²` with `f'' ∈ UC_b(ℝ)`. Then, in the norm of `UC_b(ℝ)`,
`t⁻¹ (e^{tL_c} f − f) → f'' + c f` as `t → 0⁺`. -/
theorem tendsto_heatSGUCb_generator_ucb {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) (hcu : c ∈ ucb)
    (f f₂ : ucb) (hf : ContDiff ℝ 2 ⇑(f : ℝ →ᵇ ℝ))
    (hf₂ : ∀ x, iteratedDeriv 2 ⇑(f : ℝ →ᵇ ℝ) x = (f₂ : ℝ →ᵇ ℝ) x) :
    Tendsto (fun t : ℝ => t⁻¹ • (heatSGUCb t c f - f)) (𝓝[>] 0)
      (𝓝 (f₂ + ⟨c * (f : ℝ →ᵇ ℝ), mul_mem_ucb hcu f.2⟩)) := by
  set F : ℝ →ᵇ ℝ := (f : ℝ →ᵇ ℝ) with hFdef
  set F₂ : ℝ →ᵇ ℝ := (f₂ : ℝ →ᵇ ℝ) with hF₂def
  set B := ‖F‖ with hBdef
  set K := ‖F₂‖ with hKdef
  have hB0 : 0 ≤ B := norm_nonneg _
  have hcu' : UniformContinuous (c : ℝ → ℝ) := mem_ucb.mp hcu
  have hFu : UniformContinuous (F : ℝ → ℝ) := mem_ucb.mp f.2
  have hF₂u : UniformContinuous (F₂ : ℝ → ℝ) := mem_ucb.mp f₂.2
  set g₁ : ℝ → ℝ := fun z => B + F z with hg₁def
  set g₂ : ℝ → ℝ := fun _ => B with hg₂def
  have hg₁ : ContDiff ℝ 2 g₁ := contDiff_const.add hf
  have hg₂ : ContDiff ℝ 2 g₂ := contDiff_const
  have hd₁ : ∀ x, iteratedDeriv 2 g₁ x = F₂ x := fun x => by
    rw [hg₁def, iteratedDeriv_const_add (by norm_num) B, hf₂ x]
  have hd₂ : ∀ x, iteratedDeriv 2 g₂ x = 0 := fun x => by
    rw [hg₂def, iteratedDeriv_const]; simp
  have hd₁f : iteratedDeriv 2 g₁ = ⇑F₂ := funext hd₁
  have hd₂f : iteratedDeriv 2 g₂ = fun _ => 0 := funext hd₂
  have h₁0 : ∀ y, 0 ≤ g₁ y := fun y => by
    have := abs_apply_le_norm F y
    simp only [hg₁def]; linarith [(abs_le.mp this).1]
  have h₁B : ∀ y, g₁ y ≤ 2 * B := fun y => by
    have := abs_apply_le_norm F y
    simp only [hg₁def]; linarith [(abs_le.mp this).2]
  have h₂0 : ∀ y, 0 ≤ g₂ y := fun _ => hB0
  have h₂B : ∀ y, g₂ y ≤ 2 * B := fun _ => by simp only [hg₂def]; linarith
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨τ₁, hτ₁, h₁⟩ := exists_heatSG_generator_close hc hcu' hg₁ h₁0 h₁B
    (uniformContinuous_const.add hFu) (K := K)
    (fun y => by rw [hd₁ y]; exact abs_apply_le_norm F₂ y) (by rw [hd₁f]; exact hF₂u)
    (show 0 < ε / 4 by positivity)
  obtain ⟨τ₂, hτ₂, h₂⟩ := exists_heatSG_generator_close hc hcu' hg₂ h₂0 h₂B
    uniformContinuous_const (K := 0)
    (fun y => by rw [hd₂ y, abs_zero]) (by rw [hd₂f]; exact uniformContinuous_const)
    (show 0 < ε / 4 by positivity)
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, fun {t} ht htd => ?_⟩
  have ht0 : 0 < t := ht
  rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at htd
  have htτ₁ : t < τ₁ := lt_of_lt_of_le htd (min_le_left _ _)
  have htτ₂ : t < τ₂ := lt_of_lt_of_le htd (min_le_right _ _)
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  change dist (((t⁻¹ • (heatSGUCb t c f - f) : ucb)) : ℝ →ᵇ ℝ)
    (((f₂ + ⟨c * F, mul_mem_ucb hcu f.2⟩ : ucb)) : ℝ →ᵇ ℝ) ≤ ε / 2
  refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun x => ?_
  have hS : ((heatSGUCb t c f : ucb) : ℝ →ᵇ ℝ) x = heatSG t g₁ c x - heatSG t g₂ c x := by
    rw [heatSGUCb_apply ht0 hc]
    exact heatSGSigned_eq_of_decomp hc (hg₁.continuous.measurable) (hg₂.continuous.measurable)
      h₁0 h₂0 h₁B h₂B (fun y => by simp only [hg₁def, hg₂def]; ring) ht0.le x
  have hval : (((t⁻¹ • (heatSGUCb t c f - f) : ucb)) : ℝ →ᵇ ℝ) x
      = t⁻¹ * (((heatSGUCb t c f : ucb) : ℝ →ᵇ ℝ) x - F x) := rfl
  have hlim : (((f₂ + ⟨c * F, mul_mem_ucb hcu f.2⟩ : ucb)) : ℝ →ᵇ ℝ) x = F₂ x + c x * F x := rfl
  rw [Real.dist_eq, hval, hlim, hS]
  have e₁ := h₁ t ht0 htτ₁ x
  have e₂ := h₂ t ht0 htτ₂ x
  rw [hd₁ x] at e₁
  rw [hd₂ x] at e₂
  have key : t⁻¹ * (heatSG t g₁ c x - heatSG t g₂ c x - F x) - (F₂ x + c x * F x)
      = t⁻¹ * ((heatSG t g₁ c x - g₁ x - t * (F₂ x + c x * g₁ x))
        - (heatSG t g₂ c x - g₂ x - t * (0 + c x * g₂ x))) := by
    simp only [hg₁def, hg₂def]
    field_simp
    ring
  rw [key, abs_mul, abs_of_pos (inv_pos.mpr ht0)]
  have hsum := (abs_sub _ _).trans (add_le_add e₁ e₂)
  calc t⁻¹ * |(heatSG t g₁ c x - g₁ x - t * (F₂ x + c x * g₁ x))
        - (heatSG t g₂ c x - g₂ x - t * (0 + c x * g₂ x))|
      ≤ t⁻¹ * (ε / 4 * t + ε / 4 * t) := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr ht0).le
    _ = ε / 2 := by field_simp; ring

/-- **The free case `c = 0`.** For `f ∈ UC_b(ℝ)` of class `C²` with `f'' ∈ UC_b(ℝ)`,
`t⁻¹ (e^{t∂²} f − f) → f''` in `UC_b(ℝ)` as `t → 0⁺` (here `e^{t∂²} = heatSGUCb t 0`). -/
theorem tendsto_heatSGUCb_generator_free (f f₂ : ucb) (hf : ContDiff ℝ 2 ⇑(f : ℝ →ᵇ ℝ))
    (hf₂ : ∀ x, iteratedDeriv 2 ⇑(f : ℝ →ᵇ ℝ) x = (f₂ : ℝ →ᵇ ℝ) x) :
    Tendsto (fun t : ℝ => t⁻¹ • (heatSGUCb t 0 f - f)) (𝓝[>] 0) (𝓝 f₂) := by
  have h := tendsto_heatSGUCb_generator_ucb (c := 0) (by simp) ucb.zero_mem f f₂ hf hf₂
  have h0 : (⟨(0 : ℝ →ᵇ ℝ) * (f : ℝ →ᵇ ℝ), mul_mem_ucb ucb.zero_mem f.2⟩ : ucb) = 0 := by
    apply Subtype.ext; simp
  rwa [h0, add_zero] at h

/-- **Remizov's Problem 30 on `UC_b(ℝ)`, with the semigroup structure of the defeating
coefficient.** Let `t > 0`, let `D ⊆ UC_b(ℝ)` be dense in `UC_b(ℝ)` (fixed before the coefficient),
and let `Y n f c` read `c ∈ UC_b` at finitely many points for each `n`, `f`. Then there are
`f ∈ D` and `c ∈ UC_b(ℝ)`, `‖c‖ ≤ 1/2` (in particular `‖c‖ ≤ 1`, the range in which
`heatSGUCb t c` is the Dyson semigroup), such that
* `limsup |(e^{tL_c} f)(0) − Y n f c| / ψ n = ∞`, where `e^{tL_c} = heatSGUCb t c` is
* a semigroup of bounded operators on `UC_b(ℝ)`,
* strongly continuous at `0`, and
* has strong right derivative `f'' + c f` at `0` on every `C²` function `f ∈ UC_b(ℝ)` with
  `f'' ∈ UC_b(ℝ)`, so that `C²_ucb ⊆ D(A_c)` and `A_c = ∂² + c` there (the reverse inclusion
  `D(A_c) ⊆ C²_ucb` is not part of this statement). -/
theorem exists_ucb_coeff_not_rate_dense_with_generator {t : ℝ} (ht : 0 < t)
    (D : Set (ℝ →ᵇ ℝ)) (hDu : D ⊆ ucb) (hD : ∀ g ∈ ucb, ∀ ε > 0, ∃ f ∈ D, dist f g < ε)
    (Y : ℕ → (ℝ →ᵇ ℝ) → (ℝ →ᵇ ℝ) → ℝ) (Q : ℕ → (ℝ →ᵇ ℝ) → (ℝ →ᵇ ℝ) → Finset ℝ)
    (hQ : ∀ n f c c', c ∈ ucb → c' ∈ ucb → (∀ x ∈ Q n f c, c' x = c x) → Y n f c' = Y n f c)
    (ψ : ℕ → ℝ) (hψ : ∀ n, 0 < ψ n) (hψ0 : Tendsto ψ atTop (𝓝 0)) :
    ∃ f ∈ D, ∃ hfu : f ∈ ucb, ∃ c : ℝ →ᵇ ℝ, ∃ hcu : c ∈ ucb, ‖c‖ ≤ 1 / 2 ∧
      (∀ M : ℝ, ∃ᶠ n in atTop,
        M * ψ n < |((heatSGUCb t c ⟨f, hfu⟩ : ucb) : ℝ →ᵇ ℝ) 0 - Y n f c|) ∧
      ¬ (fun n => ((heatSGUCb t c ⟨f, hfu⟩ : ucb) : ℝ →ᵇ ℝ) 0 - Y n f c) =O[atTop] ψ ∧
      (∀ s r : ℝ, 0 ≤ s → 0 ≤ r → heatSGUCb (s + r) c = (heatSGUCb r c).comp (heatSGUCb s c)) ∧
      (∀ g : ucb, Tendsto (fun s : ℝ => heatSGUCb s c g) (𝓝[≥] 0) (𝓝 g)) ∧
      (∀ g g₂ : ucb, ContDiff ℝ 2 ⇑(g : ℝ →ᵇ ℝ) →
        (∀ x, iteratedDeriv 2 ⇑(g : ℝ →ᵇ ℝ) x = (g₂ : ℝ →ᵇ ℝ) x) →
        Tendsto (fun s : ℝ => s⁻¹ • (heatSGUCb s c g - g)) (𝓝[>] 0)
          (𝓝 (g₂ + ⟨c * (g : ℝ →ᵇ ℝ), mul_mem_ucb hcu g.2⟩))) := by
  have h1 : (1 : ℝ →ᵇ ℝ) ∈ ucb := by
    change UniformContinuous ((1 : ℝ →ᵇ ℝ) : ℝ → ℝ)
    exact uniformContinuous_const
  obtain ⟨f, hfD, hf⟩ := hD 1 h1 (1 / 2) (by norm_num)
  have hfy : ∀ y, |f y - 1| ≤ 1 / 2 := fun y => by
    have := (dist_coe_le_dist (f := f) (g := 1) y).trans hf.le
    simpa [Real.dist_eq] using this
  have hf1 : ∀ y, 1 / 2 ≤ f y := fun y => by linarith [(abs_le.mp (hfy y)).1]
  have hf2 : ∀ y, f y ≤ 3 / 2 := fun y => by linarith [(abs_le.mp (hfy y)).2]
  obtain ⟨c, hcS, hc, hfr, hO⟩ := exists_ucb_coeff_not_rate_heatSG ht (f := f) hf1 hf2
    (Y · f) (Q · f) (fun n c c' => hQ n f c c') ψ hψ hψ0
  have hc1 : ‖c‖ ≤ 1 := hc.trans (by norm_num)
  have hfu : f ∈ ucb := hDu hfD
  have hval : ((heatSGUCb t c ⟨f, hfu⟩ : ucb) : ℝ →ᵇ ℝ) 0 = heatSG t f c 0 :=
    heatSGUCb_eq_heatSG_of_nonneg ht hc1 ⟨f, hfu⟩ (fun y => by linarith [hf1 y]) 0
  refine ⟨f, hfD, hfu, c, hcS, hc, ?_, ?_, fun s r hs hr => heatSGUCb_add hc1 hr hs,
    fun g => tendsto_heatSGUCb_zero hc1 g,
    fun g g₂ hg hg₂ => tendsto_heatSGUCb_generator_ucb hc1 hcS g g₂ hg hg₂⟩
  · rw [hval]; exact hfr
  · rw [hval]; exact hO

end UCbGenerator

end RemizovProblem30Generator
