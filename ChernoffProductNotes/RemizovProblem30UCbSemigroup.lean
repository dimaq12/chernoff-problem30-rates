import Mathlib
import ChernoffProductNotes.RemizovProblem30SemigroupLaw

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false
set_option linter.unusedVariables false

/-!
# Lipschitz smoothing, `UC_b(ℝ)`-invariance and the `C₀`-semigroup on `UC_b(ℝ)`

`RemizovProblem30HeatInputs` defines `e^{t(∂² + c)} f` as the Dyson series `heatSG t f c` around
the heat semigroup, and `RemizovProblem30SemigroupLaw` proves its semigroup law and continuity in
`x`. This file proves, on the same definitions:

* `lintegral_ofReal_heatKernel_sub_le`: the one-sided `L¹`-shift bound
  `∫ (p_u(a − y) − p_u(b − y))⁺ dy ≤ |a − b| / √(4πu)` (unimodality and translation invariance,
  no differentiation under the integral), and `integral_abs_heatKernel_sub_le`:
  `∫ |p_u(a − y) − p_u(b − y)| dy ≤ |a − b| / √(πu)`.
* `heat_conv_le_add`, `dysonTerm_le_add_lip`, `dysonSum_le_add_lip`: global Lipschitz bounds in `x`
  for the heat convolution, every Dyson term and the Dyson series, for data bounded above
  (the singular factor `(s − r)^{−1/2}` is integrated in `lintegral_Ioc_inv_sqrt`).
* `abs_heatSG_sub_le`, `lipschitzWith_heatSG`, `uniformContinuous_heatSG`: for `t > 0`,
  `‖c‖ ≤ 1` and any measurable datum bounded above, `x ↦ e^{tL_c} f(x)` is globally Lipschitz,
  with the explicit constant `heatLipConst t (max M 0)`.
* `heatSGBounded_mem_ucb`: `heatSGBounded t f c ∈ UC_b(ℝ)` for all `t`, `f`, `c`.
* `dysonTerm_add_datum`, `dysonSum_add_datum`, `heatSG_add_datum`, `heatSG_smul_datum`:
  additivity and positive homogeneity in the datum.
* `heatSGSigned t c f = e^{tL_c} f⁺ − e^{tL_c} f⁻`, its independence of the decomposition
  (`heatSGSigned_eq_of_decomp`), linearity and the bound `|e^{tL_c} f| ≤ e^t ‖f‖`.
* `heatSGUCb t c : ucb →L[ℝ] ucb`, with `heatSGUCb_eq_heatSG_of_nonneg` (agreement with `heatSG`
  on the positive cone), `norm_heatSGUCb_apply_le`, `heatSGUCb_zero`, the semigroup law
  `heatSGUCb_add`, and strong continuity `tendsto_heatSGUCb_zero` in the uniform norm.

So for `‖c‖ ≤ 1` the Dyson-series semigroup is a `C₀`-semigroup of bounded linear operators on
`UC_b(ℝ)` with `‖e^{tL_c}‖ ≤ e^t`. For `t ≤ 0` (and, as a convention, for `‖c‖ > 1`) `heatSGUCb`
is the identity. That its generator is the closure of `∂² + c` on smooth functions is the classical
Dyson–Phillips theorem and is not formalised here.
-/

namespace RemizovProblem30UCbSemigroup

open MeasureTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal
open RemizovProblem30HeatInputs RemizovProblem30SemigroupLaw

/-! ## The `L¹`-shift bound for the heat kernel -/

section KernelShift

lemma heatKernel_le_peak (u z : ℝ) : heatKernel u z ≤ (Real.sqrt (4 * Real.pi * u))⁻¹ := by
  rcases le_or_gt u 0 with hu | hu
  · rw [heatKernel_of_nonpos hu]; exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  · unfold heatKernel
    have h : Real.exp (-z ^ 2 / (4 * u)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ z ^ 2 / (4 * u) := by positivity
      rw [neg_div]; linarith
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) h

lemma heatKernel_neg (u z : ℝ) : heatKernel u (-z) = heatKernel u z := by
  unfold heatKernel; rw [neg_sq]

lemma heatKernel_anti {u : ℝ} (hu : 0 < u) {y z : ℝ} (h : z ^ 2 ≤ y ^ 2) :
    heatKernel u y ≤ heatKernel u z := by
  unfold heatKernel
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  rw [div_le_div_iff_of_pos_right (by positivity)]
  linarith

lemma measurable_ofReal_heatKernel_sub (u a b : ℝ) :
    Measurable fun y => ENNReal.ofReal (heatKernel u (a - y) - heatKernel u (b - y)) :=
  ENNReal.measurable_ofReal.comp
    (((continuous_heatKernel u).comp (continuous_const.sub continuous_id)).sub
      ((continuous_heatKernel u).comp (continuous_const.sub continuous_id))).measurable

lemma lintegral_ofReal_heatKernel_sub_le_of_le {u : ℝ} (hu : 0 < u) {a b : ℝ} (hab : b ≤ a) :
    ∫⁻ y, ENNReal.ofReal (heatKernel u (a - y) - heatKernel u (b - y))
      ≤ ENNReal.ofReal ((a - b) * (Real.sqrt (4 * Real.pi * u))⁻¹) := by
  -- the positive part lives on `y > m`, `m = (a + b)/2`
  have hsupp : Function.support (fun y => ENNReal.ofReal (heatKernel u (a - y) - heatKernel u (b - y)))
      ⊆ Ioi ((a + b) / 2) := by
    intro y hy
    by_contra hy'
    simp only [mem_Ioi, not_lt] at hy'
    apply hy
    simp only [ENNReal.ofReal_eq_zero, sub_nonpos]
    refine heatKernel_anti hu ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (by linarith : (0 : ℝ) ≤ a + b - 2 * y)]
  rw [← setLIntegral_eq_of_support_subset hsupp]
  have hpt : ∀ y ∈ Ioi ((a + b) / 2),
      ENNReal.ofReal (heatKernel u (a - y) - heatKernel u (b - y)) + hk u (b - y) = hk u (a - y) := by
    intro y hy
    simp only [mem_Ioi] at hy
    have hle : heatKernel u (b - y) ≤ heatKernel u (a - y) := heatKernel_anti hu (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (by linarith : (0 : ℝ) ≤ 2 * y - a - b)])
    rw [hk, hk, ← ENNReal.ofReal_add (sub_nonneg.mpr hle) (heatKernel_nonneg _ _), sub_add_cancel]
  -- translation by `a − b`
  have htr : ∫⁻ y in Ioi ((a + b) / 2), hk u (a - y)
      = ∫⁻ y in Ioi ((a + b) / 2 - (a - b)), hk u (b - y) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_add_right_eq_self (μ := volume)
        ((Ioi ((a + b) / 2)).indicator (fun y => hk u (a - y))) (a - b)]
    refine lintegral_congr fun y => ?_
    by_cases hy : (a + b) / 2 - (a - b) < y
    · have h1 : y + (a - b) ∈ Ioi ((a + b) / 2) := by simp only [mem_Ioi]; linarith
      have h2 : y ∈ Ioi ((a + b) / 2 - (a - b)) := hy
      rw [indicator_of_mem h1, indicator_of_mem h2, show a - (y + (a - b)) = b - y by ring]
    · have h1 : y + (a - b) ∉ Ioi ((a + b) / 2) := by
        simp only [mem_Ioi, not_lt] at hy ⊢; linarith
      have h2 : y ∉ Ioi ((a + b) / 2 - (a - b)) := hy
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
  have hsplit : ∫⁻ y in Ioi ((a + b) / 2 - (a - b)), hk u (b - y)
      = (∫⁻ y in Ioc ((a + b) / 2 - (a - b)) ((a + b) / 2), hk u (b - y))
        + ∫⁻ y in Ioi ((a + b) / 2), hk u (b - y) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by linarith : (a + b) / 2 - (a - b) ≤ (a + b) / 2),
      lintegral_union measurableSet_Ioi
        (by rw [Set.disjoint_left]; intro y hy1 hy2; exact absurd hy1.2 (not_le.mpr hy2))]
  have hfin : ∫⁻ y in Ioi ((a + b) / 2), hk u (b - y) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((setLIntegral_le_lintegral _ _).trans (lintegral_hk_le_one u b))
  have key : (∫⁻ y in Ioi ((a + b) / 2), ENNReal.ofReal (heatKernel u (a - y) - heatKernel u (b - y)))
        + ∫⁻ y in Ioi ((a + b) / 2), hk u (b - y)
      = (∫⁻ y in Ioc ((a + b) / 2 - (a - b)) ((a + b) / 2), hk u (b - y))
        + ∫⁻ y in Ioi ((a + b) / 2), hk u (b - y) := by
    rw [← hsplit, ← htr, ← lintegral_add_right _ (measurable_hk_sub u b)]
    exact setLIntegral_congr_fun measurableSet_Ioi hpt
  refine (ENNReal.le_of_add_le_add_right hfin key.le).trans ?_
  calc ∫⁻ y in Ioc ((a + b) / 2 - (a - b)) ((a + b) / 2), hk u (b - y)
      ≤ ∫⁻ y in Ioc ((a + b) / 2 - (a - b)) ((a + b) / 2),
          ENNReal.ofReal (Real.sqrt (4 * Real.pi * u))⁻¹ :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (heatKernel_le_peak u _)
    _ = ENNReal.ofReal (Real.sqrt (4 * Real.pi * u))⁻¹
          * volume (Ioc ((a + b) / 2 - (a - b)) ((a + b) / 2)) := setLIntegral_const _ _
    _ = _ := by
        rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_comm]
        congr 2; ring

/-- **One-sided `L¹`-shift bound for the heat kernel.** For `u > 0`:
`∫ (p_u(a − y) − p_u(b − y))⁺ dy ≤ |a − b| / √(4πu)`. -/
theorem lintegral_ofReal_heatKernel_sub_le {u : ℝ} (hu : 0 < u) (a b : ℝ) :
    ∫⁻ y, ENNReal.ofReal (heatKernel u (a - y) - heatKernel u (b - y))
      ≤ ENNReal.ofReal (|a - b| / Real.sqrt (4 * Real.pi * u)) := by
  rcases le_total b a with hab | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hab), div_eq_mul_inv]
    exact lintegral_ofReal_heatKernel_sub_le_of_le hu hab
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), div_eq_mul_inv]
    calc ∫⁻ y, ENNReal.ofReal (heatKernel u (a - y) - heatKernel u (b - y))
        = ∫⁻ y, ENNReal.ofReal (heatKernel u (a - -y) - heatKernel u (b - -y)) :=
          (lintegral_neg_eq_self (fun y => ENNReal.ofReal
            (heatKernel u (a - y) - heatKernel u (b - y)))).symm
      _ = ∫⁻ y, ENNReal.ofReal (heatKernel u (-a - y) - heatKernel u (-b - y)) := by
          refine lintegral_congr fun y => ?_
          rw [show a - -y = -(-a - y) by ring, show b - -y = -(-b - y) by ring, heatKernel_neg,
            heatKernel_neg]
      _ ≤ ENNReal.ofReal ((-a - -b) * (Real.sqrt (4 * Real.pi * u))⁻¹) :=
          lintegral_ofReal_heatKernel_sub_le_of_le hu (neg_le_neg hab)
      _ = _ := by congr 2; ring

/-- **The `L¹`-shift bound for the heat kernel.** For `u > 0` and all `x₁, x₂`:
`∫ |p_u(x₁ − y) − p_u(x₂ − y)| dy ≤ |x₁ − x₂| / √(πu)`. -/
theorem integral_abs_heatKernel_sub_le {u : ℝ} (hu : 0 < u) (x₁ x₂ : ℝ) :
    ∫ y, |heatKernel u (x₁ - y) - heatKernel u (x₂ - y)| ≤ |x₁ - x₂| / Real.sqrt (Real.pi * u) := by
  have hcont : Continuous fun y => heatKernel u (x₁ - y) - heatKernel u (x₂ - y) :=
    ((continuous_heatKernel u).comp (continuous_const.sub continuous_id)).sub
      ((continuous_heatKernel u).comp (continuous_const.sub continuous_id))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => abs_nonneg _)
    hcont.abs.aestronglyMeasurable]
  have hsplit : ∀ y, ENNReal.ofReal |heatKernel u (x₁ - y) - heatKernel u (x₂ - y)|
      = ENNReal.ofReal (heatKernel u (x₁ - y) - heatKernel u (x₂ - y))
        + ENNReal.ofReal (heatKernel u (x₂ - y) - heatKernel u (x₁ - y)) := by
    intro y
    rcases le_total 0 (heatKernel u (x₁ - y) - heatKernel u (x₂ - y)) with h | h
    · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos
        (show heatKernel u (x₂ - y) - heatKernel u (x₁ - y) ≤ 0 by linarith), add_zero]
    · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add, neg_sub]
  have hsq : Real.sqrt (4 * Real.pi * u) = 2 * Real.sqrt (Real.pi * u) := by
    rw [show 4 * Real.pi * u = 2 ^ 2 * (Real.pi * u) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hle : ∫⁻ y, ENNReal.ofReal |heatKernel u (x₁ - y) - heatKernel u (x₂ - y)|
      ≤ ENNReal.ofReal (|x₁ - x₂| / Real.sqrt (Real.pi * u)) := by
    simp_rw [hsplit]
    rw [lintegral_add_left (measurable_ofReal_heatKernel_sub u x₁ x₂)]
    calc _ ≤ ENNReal.ofReal (|x₁ - x₂| / Real.sqrt (4 * Real.pi * u))
          + ENNReal.ofReal (|x₂ - x₁| / Real.sqrt (4 * Real.pi * u)) :=
          add_le_add (lintegral_ofReal_heatKernel_sub_le hu x₁ x₂)
            (lintegral_ofReal_heatKernel_sub_le hu x₂ x₁)
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), abs_sub_comm x₂ x₁, hsq]
          congr 1
          have : 0 < Real.sqrt (Real.pi * u) := Real.sqrt_pos.mpr (by positivity)
          field_simp
          ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

end KernelShift

/-! ## Global Lipschitz bounds in `x` -/

section Lipschitz

/-- Lipschitz bound for the heat convolution of a datum `0 ≤ G ≤ B` (any `u`; trivial for `u ≤ 0`):
`P_u G(a) ≤ P_u G(b) + B |a − b| / √(4πu)`. -/
theorem heat_conv_le_add {u : ℝ} (a b : ℝ) {G : ℝ → ℝ≥0∞} (hG : Measurable G) {B : ℝ≥0∞}
    (hGB : ∀ y, G y ≤ B) :
    ∫⁻ y, hk u (a - y) * G y
      ≤ (∫⁻ y, hk u (b - y) * G y) + B * ENNReal.ofReal (|a - b| / Real.sqrt (4 * Real.pi * u)) := by
  rcases le_or_gt u 0 with hu | hu
  · simp [hk, heatKernel_of_nonpos hu]
  have hpt : ∀ y, hk u (a - y) * G y ≤ hk u (b - y) * G y
      + ENNReal.ofReal (heatKernel u (a - y) - heatKernel u (b - y)) * B := by
    intro y
    calc hk u (a - y) * G y
        ≤ (hk u (b - y) + ENNReal.ofReal (heatKernel u (a - y) - heatKernel u (b - y))) * G y := by
          gcongr
          rw [hk, hk, add_comm]
          calc ENNReal.ofReal (heatKernel u (a - y))
              = ENNReal.ofReal ((heatKernel u (a - y) - heatKernel u (b - y))
                  + heatKernel u (b - y)) := by rw [sub_add_cancel]
            _ ≤ _ := ENNReal.ofReal_add_le
      _ = hk u (b - y) * G y
            + ENNReal.ofReal (heatKernel u (a - y) - heatKernel u (b - y)) * G y := add_mul _ _ _
      _ ≤ _ := by gcongr; exact hGB y
  calc ∫⁻ y, hk u (a - y) * G y
      ≤ ∫⁻ y, (hk u (b - y) * G y
          + ENNReal.ofReal (heatKernel u (a - y) - heatKernel u (b - y)) * B) := lintegral_mono hpt
    _ = (∫⁻ y, hk u (b - y) * G y)
          + (∫⁻ y, ENNReal.ofReal (heatKernel u (a - y) - heatKernel u (b - y))) * B := by
        rw [lintegral_add_left (f := fun y => hk u (b - y) * G y) ((measurable_hk_sub u b).mul hG),
          lintegral_mul_const _ (measurable_ofReal_heatKernel_sub u a b)]
    _ ≤ _ := by
        rw [mul_comm B]
        gcongr
        exact lintegral_ofReal_heatKernel_sub_le hu a b

/-- `∫_{(0,s]} K / √(4π(s − r)) dr = K √s / √π`. -/
lemma lintegral_Ioc_inv_sqrt {s : ℝ} (hs : 0 ≤ s) {K : ℝ} (hK : 0 ≤ K) :
    ∫⁻ r in Ioc 0 s, ENNReal.ofReal (K / Real.sqrt (4 * Real.pi * (s - r)))
      = ENNReal.ofReal (K * (Real.sqrt s / Real.sqrt Real.pi)) := by
  have hsq4 : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  set φ : ℝ → ℝ := fun r => K / Real.sqrt (4 * Real.pi) * (s - r) ^ (-(1 / 2 : ℝ)) with hφ
  have heq : ∀ r ∈ Ioc 0 s, K / Real.sqrt (4 * Real.pi * (s - r)) = φ r := by
    intro r hr
    have hsr : 0 ≤ s - r := sub_nonneg.mpr hr.2
    simp only [hφ]
    rw [Real.sqrt_mul (by positivity), Real.rpow_neg hsr, ← Real.sqrt_eq_rpow]
    field_simp
  have hint0 : IntervalIntegrable (fun r : ℝ => (s - r) ^ (-(1 / 2 : ℝ))) volume 0 s := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := s) (b := 0)
      (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left s
    simpa only [sub_self, sub_zero] using h
  have hint : IntegrableOn φ (Ioc 0 s) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp (hint0.const_mul _)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 s)] φ :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr => by
      simp only [hφ]
      have := Real.rpow_nonneg (sub_nonneg.mpr hr.2) (-(1 / 2 : ℝ))
      positivity)
  have hval : ∫ r in (0 : ℝ)..s, (s - r) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt s := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ (-(1 / 2 : ℝ))) s, sub_self, sub_zero,
      integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), Real.sqrt_eq_rpow]
    norm_num
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioc (fun r hr => by rw [heq r hr]),
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hs]
  congr 1
  simp only [hφ]
  rw [intervalIntegral.integral_const_mul, hval, hsq4]
  field_simp

/-- The Lipschitz constants of the Dyson terms:
`dysonLip M 0 s = M / √(4πs)`, `dysonLip M (N+1) s = 2M (2s)^N/N! · √s/√π`. -/
noncomputable def dysonLip (M : ℝ) : ℕ → ℝ → ℝ
  | 0, s => M / Real.sqrt (4 * Real.pi * s)
  | N + 1, s => 2 * M * ((2 * s) ^ N / N.factorial) * (Real.sqrt s / Real.sqrt Real.pi)

lemma dysonLip_nonneg {M : ℝ} (hM : 0 ≤ M) (N : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ dysonLip M N s := by
  cases N with
  | zero => simp only [dysonLip]; positivity
  | succ N => simp only [dysonLip]; positivity

variable {V f : ℝ → ℝ≥0∞}

/-- **Global Lipschitz bound for every Dyson term** (`s > 0`, `V ≤ 2`, `f ≤ M`, measurable):
`A_N(s)(a) ≤ A_N(s)(b) + dysonLip M N s · |a − b|`. -/
theorem dysonTerm_le_add_lip (hV : Measurable V) (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hV2 : ∀ y, V y ≤ 2) (hfM : ∀ y, f y ≤ ENNReal.ofReal M) (N : ℕ) {s : ℝ} (hs : 0 < s)
    (a b : ℝ) :
    dysonTerm V f N s a ≤ dysonTerm V f N s b + ENNReal.ofReal (dysonLip M N s * |a - b|) := by
  cases N with
  | zero =>
    simp only [dysonTerm_zero, dysonLip]
    refine (heat_conv_le_add a b hf hfM).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hM]
    congr 2
    ring
  | succ N =>
    have hB := measurable_dysonTerm hV hf N
    set C : ℝ := 2 * M * ((2 * s) ^ N / N.factorial) with hCdef
    have hC0 : 0 ≤ C := by positivity
    have hGr : ∀ r ∈ Ioc 0 s, ∀ y, V y * dysonTerm V f N r y ≤ ENNReal.ofReal C := by
      intro r hr y
      have h1 := dysonTerm_le hM hV2 hfM N r hr.1.le y
      have h2 : ENNReal.ofReal (M * ((2 * r) ^ N / N.factorial))
          ≤ ENNReal.ofReal (M * ((2 * s) ^ N / N.factorial)) := by
        apply ENNReal.ofReal_le_ofReal
        have : (2 * r) ^ N ≤ (2 * s) ^ N :=
          pow_le_pow_left₀ (by linarith [hr.1]) (by linarith [hr.2]) N
        gcongr
      calc V y * dysonTerm V f N r y ≤ 2 * ENNReal.ofReal (M * ((2 * s) ^ N / N.factorial)) :=
            mul_le_mul' (hV2 y) (h1.trans h2)
        _ = ENNReal.ofReal C := by
            rw [hCdef, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
    rw [dysonTerm_succ, dysonTerm_succ]
    calc ∫⁻ r in Ioc 0 s, ∫⁻ y, hk (s - r) (a - y) * (V y * dysonTerm V f N r y)
        ≤ ∫⁻ r in Ioc 0 s, ((∫⁻ y, hk (s - r) (b - y) * (V y * dysonTerm V f N r y))
            + ENNReal.ofReal C
              * ENNReal.ofReal (|a - b| / Real.sqrt (4 * Real.pi * (s - r)))) :=
          setLIntegral_mono' measurableSet_Ioc fun r hr =>
            heat_conv_le_add (G := fun y => V y * dysonTerm V f N r y) a b
              (hV.mul (hB.comp (measurable_const.prodMk measurable_id))) (hGr r hr)
      _ = (∫⁻ r in Ioc 0 s, ∫⁻ y, hk (s - r) (b - y) * (V y * dysonTerm V f N r y))
            + ∫⁻ r in Ioc 0 s, ENNReal.ofReal (C * |a - b| / Real.sqrt (4 * Real.pi * (s - r))) := by
          rw [lintegral_add_left (measurable_duhamel_inner hV hB s b)]
          congr 1
          refine lintegral_congr fun r => ?_
          rw [← ENNReal.ofReal_mul hC0, mul_div_assoc]
      _ = _ := by
          rw [lintegral_Ioc_inv_sqrt hs.le (by positivity)]
          congr 2
          simp only [dysonLip, hCdef]
          ring

/-- **Global Lipschitz bound for the Dyson series** (`s > 0`, `V ≤ 2`, `f ≤ M`, measurable):
`e^{s(∂²+V)}f(a) ≤ e^{s(∂²+V)}f(b) + (M/√(4πs) + 2M (√s/√π) e^{2s}) |a − b|`. -/
theorem dysonSum_le_add_lip (hV : Measurable V) (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hV2 : ∀ y, V y ≤ 2) (hfM : ∀ y, f y ≤ ENNReal.ofReal M) {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    dysonSum V f s a ≤ dysonSum V f s b + ENNReal.ofReal
      ((M / Real.sqrt (4 * Real.pi * s)
        + 2 * M * (Real.sqrt s / Real.sqrt Real.pi) * Real.exp (2 * s)) * |a - b|) := by
  have h1 : HasSum (fun N : ℕ => dysonLip M (N + 1) s * |a - b|)
      (2 * M * (Real.sqrt s / Real.sqrt Real.pi) * Real.exp (2 * s) * |a - b|) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * s)
    rw [← Real.exp_eq_exp_ℝ] at h
    convert (h.mul_left (2 * M * (Real.sqrt s / Real.sqrt Real.pi))).mul_right |a - b| using 1
    funext N
    simp only [dysonLip]
    ring
  have hsum : HasSum (fun N : ℕ => dysonLip M N s * |a - b|)
      ((M / Real.sqrt (4 * Real.pi * s)
        + 2 * M * (Real.sqrt s / Real.sqrt Real.pi) * Real.exp (2 * s)) * |a - b|) := by
    have h2 := (hasSum_nat_add_iff (f := fun N : ℕ => dysonLip M N s * |a - b|) 1).mp h1
    rw [Finset.sum_range_one] at h2
    convert h2 using 1
    simp only [dysonLip]
    ring
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun N => mul_nonneg (dysonLip_nonneg hM N hs.le) (abs_nonneg _)) hsum.summable,
    dysonSum, dysonSum, ← tsum_add]
  exact tsum_le_tsum fun N => dysonTerm_le_add_lip hV hf hM hV2 hfM N hs a b

/-- The explicit Lipschitz constant of `x ↦ e^{tL_c} f(x)` for `f ≤ M` (`M ≥ 0`):
`e^{−t} (M/√(4πt) + 2M (√t/√π) e^{2t})`. -/
noncomputable def heatLipConst (t M : ℝ) : ℝ :=
  Real.exp (-t) * (M / Real.sqrt (4 * Real.pi * t)
    + 2 * M * (Real.sqrt t / Real.sqrt Real.pi) * Real.exp (2 * t))

lemma heatLipConst_nonneg {t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M) : 0 ≤ heatLipConst t M := by
  unfold heatLipConst; positivity

/-- **Global Lipschitz smoothing of `heatSG`.** For `t > 0`, `‖c‖ ≤ 1` and measurable `f ≤ M`:
`|e^{tL_c}f(a) − e^{tL_c}f(b)| ≤ heatLipConst t (max M 0) · |a − b|`. -/
theorem abs_heatSG_sub_le {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) {f : ℝ → ℝ} (hfm : Measurable f) {M : ℝ}
    (hfM : ∀ y, f y ≤ M) {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    |heatSG t f c a - heatSG t f c b| ≤ heatLipConst t (max M 0) * |a - b| := by
  have hF : Measurable fun y => ENNReal.ofReal (f y) := ENNReal.measurable_ofReal.comp hfm
  set L : ℝ := M / Real.sqrt (4 * Real.pi * t) with hL
  set L' : ℝ := max M 0 / Real.sqrt (4 * Real.pi * t)
    + 2 * max M 0 * (Real.sqrt t / Real.sqrt Real.pi) * Real.exp (2 * t) with hL'
  have hL'0 : 0 ≤ L' := by
    have := le_max_right M 0
    positivity
  have e1 := toReal_le_add_of_le (mul_nonneg hL'0 (abs_nonneg (a - b)))
    (dysonSum_shiftedPot_ne_top' hc hfM ht.le b)
    (dysonSum_le_add_lip (measurable_shiftedPot c) hF (le_max_right M 0) (shiftedPot_le_two hc)
      (ofReal_le_ofReal_max hfM) ht a b)
  have e2 := toReal_le_add_of_le (mul_nonneg hL'0 (abs_nonneg (b - a)))
    (dysonSum_shiftedPot_ne_top' hc hfM ht.le a)
    (dysonSum_le_add_lip (measurable_shiftedPot c) hF (le_max_right M 0) (shiftedPot_le_two hc)
      (ofReal_le_ofReal_max hfM) ht b a)
  rw [abs_sub_comm b a] at e2
  unfold heatSG heatLipConst
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Lipschitz smoothing**: for `t > 0`, `‖c‖ ≤ 1` and any measurable datum bounded above,
`x ↦ e^{tL_c} f(x)` is globally Lipschitz. -/
theorem lipschitzWith_heatSG {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) {f : ℝ → ℝ} (hfm : Measurable f) {M : ℝ}
    (hfM : ∀ y, f y ≤ M) {t : ℝ} (ht : 0 < t) : ∃ K : ℝ≥0, LipschitzWith K (heatSG t f c) := by
  refine ⟨Real.toNNReal (heatLipConst t (max M 0)), LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  rw [Real.dist_eq, Real.dist_eq,
    Real.coe_toNNReal _ (heatLipConst_nonneg ht.le (le_max_right M 0))]
  exact abs_heatSG_sub_le hc hfm hfM ht a b

/-- **Strong Feller / parabolic smoothing into `UC_b(ℝ)`**: for `t > 0`, `‖c‖ ≤ 1` and any
measurable datum bounded above, `x ↦ e^{tL_c} f(x)` is uniformly continuous. -/
theorem uniformContinuous_heatSG {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) {f : ℝ → ℝ} (hfm : Measurable f)
    {M : ℝ} (hfM : ∀ y, f y ≤ M) {t : ℝ} (ht : 0 < t) : UniformContinuous (heatSG t f c) := by
  obtain ⟨K, hK⟩ := lipschitzWith_heatSG hc hfm hfM ht
  exact hK.uniformContinuous

/-- **`UC_b(ℝ)`-invariance**, unconditionally: `heatSGBounded t f c ∈ UC_b(ℝ)` for all `t`, `f`, `c`
(it is `e^{tL_c} f` for `t > 0`, `‖c‖ ≤ 1`, and `0` otherwise). -/
theorem heatSGBounded_mem_ucb (t : ℝ) (f c : ℝ →ᵇ ℝ) : heatSGBounded t f c ∈ ucb := by
  by_cases h : 0 < t ∧ ‖c‖ ≤ 1
  · rw [mem_ucb]
    have : ⇑(heatSGBounded t f c) = heatSG t f c := funext (heatSGBounded_apply h.1 f h.2)
    rw [this]
    exact uniformContinuous_heatSG h.2 f.continuous.measurable
      (fun y => (le_abs_self _).trans (abs_apply_le_norm f y)) h.1
  · simp only [heatSGBounded, h, ↓reduceDIte]
    exact ucb.zero_mem

end Lipschitz

/-! ## Linearity in the datum -/

section Linear

/-- Additivity of the Dyson terms in the datum. -/
theorem dysonTerm_add_datum {V F₁ F₂ : ℝ → ℝ≥0∞} (hV : Measurable V) (h₁ : Measurable F₁)
    (h₂ : Measurable F₂) (N : ℕ) :
    ∀ s x, dysonTerm V (F₁ + F₂) N s x = dysonTerm V F₁ N s x + dysonTerm V F₂ N s x := by
  induction N with
  | zero =>
    intro s x
    simp only [dysonTerm_zero, Pi.add_apply, mul_add]
    exact lintegral_add_left ((measurable_hk_sub s x).mul h₁) _
  | succ N ih =>
    intro s x
    simp only [dysonTerm_succ]
    rw [← lintegral_add_left (measurable_duhamel_inner hV (measurable_dysonTerm hV h₁ N) s x)]
    refine lintegral_congr fun r => ?_
    rw [← lintegral_add_left (measurable_inner_y hV (measurable_dysonTerm hV h₁ N) (s - r) x r)]
    refine lintegral_congr fun y => ?_
    rw [ih r y]
    ring

/-- Additivity of the Dyson series in the datum. -/
theorem dysonSum_add_datum {V F₁ F₂ : ℝ → ℝ≥0∞} (hV : Measurable V) (h₁ : Measurable F₁)
    (h₂ : Measurable F₂) (t x : ℝ) :
    dysonSum V (F₁ + F₂) t x = dysonSum V F₁ t x + dysonSum V F₂ t x := by
  simp only [dysonSum, dysonTerm_add_datum hV h₁ h₂]
  exact tsum_add

lemma heatSG_congr_ofReal {t : ℝ} {f g : ℝ → ℝ} {c : ℝ →ᵇ ℝ}
    (h : ∀ y, ENNReal.ofReal (f y) = ENNReal.ofReal (g y)) (x : ℝ) :
    heatSG t f c x = heatSG t g c x := by
  have : (fun y => ENNReal.ofReal (f y)) = fun y => ENNReal.ofReal (g y) := funext h
  simp only [heatSG]
  rw [this]

lemma heatSG_zero_datum (t : ℝ) (c : ℝ →ᵇ ℝ) (x : ℝ) : heatSG t (fun _ => 0) c x = 0 := by
  have h : (fun _ : ℝ => ENNReal.ofReal 0) = fun _ => (0 : ℝ≥0∞) * 1 := by
    funext y; simp
  simp only [heatSG]
  rw [h, dysonSum_const_mul _ (fun _ => 1) ENNReal.zero_ne_top, zero_mul, ENNReal.toReal_zero,
    mul_zero]

/-- Additivity of `heatSG` on nonnegative data. -/
theorem heatSG_add_datum {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) {g₁ g₂ : ℝ → ℝ} (hm₁ : Measurable g₁)
    (hm₂ : Measurable g₂) (h₁ : ∀ y, 0 ≤ g₁ y) (h₂ : ∀ y, 0 ≤ g₂ y) {M : ℝ}
    (hM₁ : ∀ y, g₁ y ≤ M) (hM₂ : ∀ y, g₂ y ≤ M) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    heatSG t (fun y => g₁ y + g₂ y) c x = heatSG t g₁ c x + heatSG t g₂ c x := by
  have hfun : (fun y => ENNReal.ofReal (g₁ y + g₂ y))
      = (fun y => ENNReal.ofReal (g₁ y)) + fun y => ENNReal.ofReal (g₂ y) :=
    funext fun y => ENNReal.ofReal_add (h₁ y) (h₂ y)
  simp only [heatSG]
  rw [hfun, dysonSum_add_datum (F₁ := fun y => ENNReal.ofReal (g₁ y))
    (F₂ := fun y => ENNReal.ofReal (g₂ y)) (measurable_shiftedPot c)
    (ENNReal.measurable_ofReal.comp hm₁) (ENNReal.measurable_ofReal.comp hm₂), ENNReal.toReal_add
    (dysonSum_shiftedPot_ne_top' hc hM₁ ht x) (dysonSum_shiftedPot_ne_top' hc hM₂ ht x), mul_add]

/-- Positive homogeneity of `heatSG` in the datum. -/
theorem heatSG_smul_datum {a : ℝ} (ha : 0 ≤ a) (t : ℝ) (g : ℝ → ℝ) (c : ℝ →ᵇ ℝ) (x : ℝ) :
    heatSG t (fun y => a * g y) c x = a * heatSG t g c x := by
  have hfun : (fun y => ENNReal.ofReal (a * g y))
      = fun y => ENNReal.ofReal a * ENNReal.ofReal (g y) :=
    funext fun y => ENNReal.ofReal_mul ha
  simp only [heatSG]
  rw [hfun, dysonSum_const_mul _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha]
  ring

/-- `e^{tL_c}` on a signed datum: `e^{tL_c} f⁺ − e^{tL_c} f⁻`. -/
noncomputable def heatSGSigned (t : ℝ) (c : ℝ →ᵇ ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  heatSG t (fun y => max (f y) 0) c x - heatSG t (fun y => max (-f y) 0) c x

lemma max_eq_max_neg_add (d : ℝ) : max d 0 = max (-d) 0 + d := by
  rcases le_total 0 d with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- Independence of the decomposition: if `f = g₁ − g₂` with `0 ≤ gᵢ ≤ M` measurable, then
`e^{tL_c} f⁺ − e^{tL_c} f⁻ = e^{tL_c} g₁ − e^{tL_c} g₂`. -/
theorem heatSGSigned_eq_of_decomp {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) {f g₁ g₂ : ℝ → ℝ}
    (hm₁ : Measurable g₁) (hm₂ : Measurable g₂) (h₁ : ∀ y, 0 ≤ g₁ y) (h₂ : ∀ y, 0 ≤ g₂ y)
    {M : ℝ} (hM₁ : ∀ y, g₁ y ≤ M) (hM₂ : ∀ y, g₂ y ≤ M) (hfg : ∀ y, f y = g₁ y - g₂ y)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    heatSGSigned t c f x = heatSG t g₁ c x - heatSG t g₂ c x := by
  have hfe : f = fun y => g₁ y - g₂ y := funext hfg
  have hfm : Measurable f := by rw [hfe]; exact hm₁.sub hm₂
  have hpM : ∀ y, max (f y) 0 ≤ M := fun y =>
    max_le (by rw [hfg]; linarith [h₂ y, hM₁ y]) ((h₁ y).trans (hM₁ y))
  have hnM : ∀ y, max (-f y) 0 ≤ M := fun y =>
    max_le (by rw [hfg]; linarith [h₁ y, hM₂ y]) ((h₂ y).trans (hM₂ y))
  have hF : (fun y => max (f y) 0 + g₂ y) = fun y => max (-f y) 0 + g₁ y := by
    funext y
    rw [max_eq_max_neg_add (f y), hfg]
    ring
  have key : heatSG t (fun y => max (f y) 0 + g₂ y) c x
      = heatSG t (fun y => max (-f y) 0 + g₁ y) c x := by rw [hF]
  rw [heatSG_add_datum hc (g₁ := fun y => max (f y) 0) (hfm.max measurable_const) hm₂ (fun y => le_max_right _ _) h₂
      (fun y => (hpM y).trans (le_max_left M M)) (fun y => (hM₂ y).trans (le_max_left M M)) ht x,
    heatSG_add_datum hc (g₁ := fun y => max (-f y) 0) (hfm.neg.max measurable_const) hm₁
      (fun y => le_max_right _ _) h₁
      (fun y => (hnM y).trans (le_max_left M M)) (fun y => (hM₁ y).trans (le_max_left M M))
      ht x] at key
  unfold heatSGSigned
  linarith

lemma max_add_max_neg_le {d B : ℝ} (h : |d| ≤ B) : max d 0 + max (-d) 0 ≤ B := by
  rcases le_total 0 d with hd | hd
  · rw [max_eq_left hd, max_eq_right (by linarith)]; linarith [le_abs_self d]
  · rw [max_eq_right hd, max_eq_left (by linarith)]; linarith [neg_abs_le d]

/-- Additivity of `heatSGSigned` (`t ≥ 0`, bounded measurable data). -/
theorem heatSGSigned_add {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) {f g : ℝ → ℝ} (hfm : Measurable f)
    (hgm : Measurable g) {B : ℝ} (hfB : ∀ y, |f y| ≤ B) (hgB : ∀ y, |g y| ≤ B) {t : ℝ}
    (ht : 0 ≤ t) (x : ℝ) :
    heatSGSigned t c (fun y => f y + g y) x = heatSGSigned t c f x + heatSGSigned t c g x := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hfB 0)
  have hfp : ∀ y, max (f y) 0 ≤ B := fun y => max_le ((le_abs_self _).trans (hfB y)) hB
  have hfn : ∀ y, max (-f y) 0 ≤ B := fun y => max_le ((neg_le_abs _).trans (hfB y)) hB
  have hgp : ∀ y, max (g y) 0 ≤ B := fun y => max_le ((le_abs_self _).trans (hgB y)) hB
  have hgn : ∀ y, max (-g y) 0 ≤ B := fun y => max_le ((neg_le_abs _).trans (hgB y)) hB
  have mfp : Measurable fun y => max (f y) 0 := hfm.max measurable_const
  have mfn : Measurable fun y => max (-f y) 0 := hfm.neg.max measurable_const
  have mgp : Measurable fun y => max (g y) 0 := hgm.max measurable_const
  have mgn : Measurable fun y => max (-g y) 0 := hgm.neg.max measurable_const
  rw [heatSGSigned_eq_of_decomp hc (g₁ := fun y => max (f y) 0 + max (g y) 0)
      (g₂ := fun y => max (-f y) 0 + max (-g y) 0) (mfp.add mgp) (mfn.add mgn)
      (fun y => add_nonneg (le_max_right _ _) (le_max_right _ _))
      (fun y => add_nonneg (le_max_right _ _) (le_max_right _ _))
      (M := B + B) (fun y => add_le_add (hfp y) (hgp y)) (fun y => add_le_add (hfn y) (hgn y))
      (fun y => by rw [max_eq_max_neg_add (f y), max_eq_max_neg_add (g y)]; ring) ht x,
    heatSG_add_datum hc (g₁ := fun y => max (f y) 0) (g₂ := fun y => max (g y) 0) mfp mgp
      (fun y => le_max_right _ _) (fun y => le_max_right _ _) hfp hgp ht,
    heatSG_add_datum hc (g₁ := fun y => max (-f y) 0) (g₂ := fun y => max (-g y) 0) mfn mgn
      (fun y => le_max_right _ _) (fun y => le_max_right _ _) hfn hgn ht]
  unfold heatSGSigned
  ring

/-- Homogeneity of `heatSGSigned`. -/
theorem heatSGSigned_smul (t : ℝ) (c : ℝ →ᵇ ℝ) (f : ℝ → ℝ) (a x : ℝ) :
    heatSGSigned t c (fun y => a * f y) x = a * heatSGSigned t c f x := by
  rcases le_total 0 a with ha | ha
  · have h1 : (fun y => max (a * f y) 0) = fun y => a * max (f y) 0 := by
      funext y; rw [mul_max_of_nonneg _ _ ha, mul_zero]
    have h2 : (fun y => max (-(a * f y)) 0) = fun y => a * max (-f y) 0 := by
      funext y; rw [mul_max_of_nonneg _ _ ha, mul_zero, mul_neg]
    unfold heatSGSigned
    rw [h1, h2, heatSG_smul_datum ha, heatSG_smul_datum ha]
    ring
  · have ha' : 0 ≤ -a := by linarith
    have h1 : (fun y => max (a * f y) 0) = fun y => -a * max (-f y) 0 := by
      funext y; rw [mul_max_of_nonneg _ _ ha', mul_zero, neg_mul_neg]
    have h2 : (fun y => max (-(a * f y)) 0) = fun y => -a * max (f y) 0 := by
      funext y; rw [mul_max_of_nonneg _ _ ha', mul_zero, neg_mul]
    unfold heatSGSigned
    rw [h1, h2, heatSG_smul_datum ha', heatSG_smul_datum ha']
    ring

/-- The bound `|e^{tL_c} f(x)| ≤ e^t ‖f‖_∞` for signed data (`t ≥ 0`, `‖c‖ ≤ 1`). -/
theorem abs_heatSGSigned_le {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) {f : ℝ → ℝ} (hfm : Measurable f) {B : ℝ}
    (hfB : ∀ y, |f y| ≤ B) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |heatSGSigned t c f x| ≤ Real.exp t * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hfB 0)
  have hfp : ∀ y, max (f y) 0 ≤ B := fun y => max_le ((le_abs_self _).trans (hfB y)) hB
  have hfn : ∀ y, max (-f y) 0 ≤ B := fun y => max_le ((neg_le_abs _).trans (hfB y)) hB
  have hsum := heatSG_add_datum hc (g₁ := fun y => max (f y) 0) (g₂ := fun y => max (-f y) 0)
    (hfm.max measurable_const) (hfm.neg.max measurable_const)
    (fun y => le_max_right _ _) (fun y => le_max_right _ _) hfp hfn ht x
  have hle := heatSG_le hc hB (fun y => max_add_max_neg_le (hfB y)) ht x
  have h1 := heatSG_nonneg t (fun y => max (f y) 0) c x
  have h2 := heatSG_nonneg t (fun y => max (-f y) 0) c x
  unfold heatSGSigned
  rw [abs_le]
  constructor <;> nlinarith

end Linear

/-! ## The operator family on `UC_b(ℝ)` -/

section UCbOperator

/-- The positive part `max f 0` of a bounded continuous function. -/
noncomputable def posPartB (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => max (f y) 0)
    (f.continuous.max continuous_const) ‖f‖ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (abs_apply_le_norm f y)) (norm_nonneg f)

lemma posPartB_apply (f : ℝ →ᵇ ℝ) (y : ℝ) : posPartB f y = max (f y) 0 := rfl

/-- `e^{tL_c} f = e^{tL_c} f⁺ − e^{tL_c} f⁻` as a bounded continuous function. -/
noncomputable def heatSGSignedB (t : ℝ) (c f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  heatSGBounded t (posPartB f) c - heatSGBounded t (posPartB (-f)) c

lemma heatSGSignedB_apply {t : ℝ} (ht : 0 < t) {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) (f : ℝ →ᵇ ℝ)
    (x : ℝ) : heatSGSignedB t c f x = heatSGSigned t c f x := by
  simp only [heatSGSignedB, FunLike.coe_sub, Pi.sub_apply,
    heatSGBounded_apply ht _ hc]
  rfl

lemma heatSGSignedB_mem_ucb (t : ℝ) (c f : ℝ →ᵇ ℝ) : heatSGSignedB t c f ∈ ucb :=
  ucb.sub_mem (heatSGBounded_mem_ucb _ _ _) (heatSGBounded_mem_ucb _ _ _)

lemma abs_apply_le_norm_ucb (f : ucb) (y : ℝ) : |(f : ℝ →ᵇ ℝ) y| ≤ ‖f‖ :=
  abs_apply_le_norm (f : ℝ →ᵇ ℝ) y

/-- The linear map `f ↦ e^{tL_c} f` on `UC_b(ℝ)` (for `t > 0`, `‖c‖ ≤ 1`). -/
noncomputable def heatSGUCbLin (t : ℝ) (c : ℝ →ᵇ ℝ) (ht : 0 < t) (hc : ‖c‖ ≤ 1) :
    ucb →ₗ[ℝ] ucb where
  toFun f := ⟨heatSGSignedB t c f, heatSGSignedB_mem_ucb t c f⟩
  map_add' f g := by
    apply Subtype.ext
    ext x
    simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply,
      heatSGSignedB_apply ht hc]
    exact heatSGSigned_add hc (f : ℝ →ᵇ ℝ).continuous.measurable
      (g : ℝ →ᵇ ℝ).continuous.measurable (B := max ‖f‖ ‖g‖)
      (fun y => (abs_apply_le_norm_ucb f y).trans (le_max_left _ _))
      (fun y => (abs_apply_le_norm_ucb g y).trans (le_max_right _ _)) ht.le x
  map_smul' a f := by
    apply Subtype.ext
    ext x
    change heatSGSignedB t c (a • (f : ℝ →ᵇ ℝ)) x = a * heatSGSignedB t c (f : ℝ →ᵇ ℝ) x
    rw [heatSGSignedB_apply ht hc, heatSGSignedB_apply ht hc]
    exact heatSGSigned_smul t c (f : ℝ →ᵇ ℝ) a x

lemma heatSGUCbLin_bound (t : ℝ) (c : ℝ →ᵇ ℝ) (ht : 0 < t) (hc : ‖c‖ ≤ 1) (f : ucb) :
    ‖heatSGUCbLin t c ht hc f‖ ≤ Real.exp t * ‖f‖ := by
  change ‖heatSGSignedB t c f‖ ≤ Real.exp t * ‖f‖
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  rw [Real.norm_eq_abs, heatSGSignedB_apply ht hc]
  exact abs_heatSGSigned_le hc (f : ℝ →ᵇ ℝ).continuous.measurable (abs_apply_le_norm_ucb f)
    ht.le x

/-- **The semigroup `e^{tL_c}` on `UC_b(ℝ)`** as bounded linear operators. For `t > 0`, `‖c‖ ≤ 1`
it is `f ↦ e^{tL_c} f⁺ − e^{tL_c} f⁻`; for `t ≤ 0` (and, by convention, `‖c‖ > 1`) it is the
identity. -/
noncomputable def heatSGUCb (t : ℝ) (c : ℝ →ᵇ ℝ) : ucb →L[ℝ] ucb :=
  if h : 0 < t ∧ ‖c‖ ≤ 1 then
    ⟨heatSGUCbLin t c h.1 h.2, AddMonoidHomClass.continuous_of_bound (heatSGUCbLin t c h.1 h.2)
      (Real.exp t) (heatSGUCbLin_bound t c h.1 h.2)⟩
  else ContinuousLinearMap.id ℝ ucb

theorem heatSGUCb_apply {t : ℝ} (ht : 0 < t) {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) (f : ucb) (x : ℝ) :
    ((heatSGUCb t c f : ucb) : ℝ →ᵇ ℝ) x = heatSGSigned t c (f : ℝ →ᵇ ℝ) x := by
  simp only [heatSGUCb, ht, hc, and_self, ↓reduceDIte]
  exact heatSGSignedB_apply ht hc _ x

theorem heatSGUCb_of_nonpos {t : ℝ} (ht : t ≤ 0) (c : ℝ →ᵇ ℝ) :
    heatSGUCb t c = ContinuousLinearMap.id ℝ ucb := by
  simp only [heatSGUCb, not_lt.mpr ht, false_and, ↓reduceDIte]

/-- `e^{0 · L_c} = id` on `UC_b(ℝ)`. -/
theorem heatSGUCb_zero (c : ℝ →ᵇ ℝ) : heatSGUCb 0 c = ContinuousLinearMap.id ℝ ucb :=
  heatSGUCb_of_nonpos le_rfl c

/-- `‖e^{tL_c} f‖ ≤ e^t ‖f‖` on `UC_b(ℝ)` (`t ≥ 0`, `‖c‖ ≤ 1`). -/
theorem norm_heatSGUCb_apply_le {t : ℝ} (ht : 0 ≤ t) {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) (f : ucb) :
    ‖heatSGUCb t c f‖ ≤ Real.exp t * ‖f‖ := by
  rcases ht.eq_or_lt with rfl | ht'
  · rw [heatSGUCb_zero, ContinuousLinearMap.id_apply, Real.exp_zero, one_mul]
  · simp only [heatSGUCb, ht', hc, and_self, ↓reduceDIte]
    exact heatSGUCbLin_bound t c ht' hc f

/-- **Agreement with `heatSG` on the positive cone**: for `t > 0`, `‖c‖ ≤ 1` and `f ∈ UC_b`,
`f ≥ 0`, `(heatSGUCb t c f)(x) = heatSG t f c x` (this covers all test data `1/2 ≤ f ≤ 3/2`). -/
theorem heatSGUCb_eq_heatSG_of_nonneg {t : ℝ} (ht : 0 < t) {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1)
    (f : ucb) (hf : ∀ x, 0 ≤ (f : ℝ →ᵇ ℝ) x) (x : ℝ) :
    ((heatSGUCb t c f : ucb) : ℝ →ᵇ ℝ) x = heatSG t (f : ℝ →ᵇ ℝ) c x := by
  rw [heatSGUCb_apply ht hc]
  have h1 : (fun y => max ((f : ℝ →ᵇ ℝ) y) 0) = ⇑(f : ℝ →ᵇ ℝ) :=
    funext fun y => max_eq_left (hf y)
  have h2 : (fun y => max (-(f : ℝ →ᵇ ℝ) y) 0) = fun _ => 0 :=
    funext fun y => max_eq_right (by linarith [hf y])
  unfold heatSGSigned
  rw [h1, h2, heatSG_zero_datum, sub_zero]

/-- **The semigroup law on `UC_b(ℝ)`**: `e^{(t+s)L_c} = e^{sL_c} e^{tL_c}` for `s, t ≥ 0`,
`‖c‖ ≤ 1`. -/
theorem heatSGUCb_add {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    heatSGUCb (t + s) c = (heatSGUCb s c).comp (heatSGUCb t c) := by
  rcases ht.eq_or_lt with rfl | ht'
  · rw [zero_add, heatSGUCb_zero, ContinuousLinearMap.comp_id]
  rcases hs.eq_or_lt with rfl | hs'
  · rw [add_zero, heatSGUCb_zero, ContinuousLinearMap.id_comp]
  refine ContinuousLinearMap.ext fun f => Subtype.ext (BoundedContinuousFunction.ext fun x => ?_)
  set F : ℝ →ᵇ ℝ := (f : ℝ →ᵇ ℝ) with hFdef
  have hFm : Measurable F := F.continuous.measurable
  have hpM : ∀ y, max (F y) 0 ≤ ‖F‖ := fun y =>
    max_le ((le_abs_self _).trans (abs_apply_le_norm F y)) (norm_nonneg F)
  have hnM : ∀ y, max (-F y) 0 ≤ ‖F‖ := fun y =>
    max_le ((neg_le_abs _).trans (abs_apply_le_norm F y)) (norm_nonneg F)
  have mp : Measurable fun y => max (F y) 0 := hFm.max measurable_const
  have mn : Measurable fun y => max (-F y) 0 := hFm.neg.max measurable_const
  rw [ContinuousLinearMap.comp_apply, heatSGUCb_apply (add_pos ht' hs') hc,
    heatSGUCb_apply hs' hc]
  have hfun : ∀ y, ((heatSGUCb t c f : ucb) : ℝ →ᵇ ℝ) y
      = heatSG t (fun y => max (F y) 0) c y - heatSG t (fun y => max (-F y) 0) c y :=
    fun y => heatSGUCb_apply ht' hc f y
  rw [heatSGSigned_eq_of_decomp hc (continuous_heatSG hc mp hpM ht').measurable
      (continuous_heatSG hc mn hnM ht').measurable (heatSG_nonneg t _ c) (heatSG_nonneg t _ c)
      (fun y => heatSG_le hc (norm_nonneg F) hpM ht'.le y)
      (fun y => heatSG_le hc (norm_nonneg F) hnM ht'.le y) hfun hs'.le x]
  unfold heatSGSigned
  rw [heatSG_add' hc mp hpM hs' ht' x, heatSG_add' hc mn hnM hs' ht' x]

end UCbOperator

/-! ## Strong continuity at `t = 0` -/

section StrongContinuity

lemma heatKernel_eq_two {t : ℝ} (ht : 0 < t) (z : ℝ) :
    heatKernel t z = Real.sqrt 2 * Real.exp (-z ^ 2 / (8 * t)) * heatKernel (2 * t) z := by
  unfold heatKernel
  have h2 : Real.sqrt (4 * Real.pi * (2 * t)) = Real.sqrt 2 * Real.sqrt (4 * Real.pi * t) := by
    rw [show 4 * Real.pi * (2 * t) = 2 * (4 * Real.pi * t) by ring, Real.sqrt_mul (by norm_num)]
  have he : Real.exp (-z ^ 2 / (4 * t))
      = Real.exp (-z ^ 2 / (8 * t)) * Real.exp (-z ^ 2 / (4 * (2 * t))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  rw [h2, he]
  field_simp

/-- Gaussian tail domination: for `δ ≤ |z|`, `p_t(z) ≤ √2 e^{−δ²/(8t)} p_{2t}(z)`. -/
lemma heatKernel_le_far {t δ z : ℝ} (ht : 0 < t) (hδ : 0 ≤ δ) (hz : δ ≤ |z|) :
    heatKernel t z ≤ Real.sqrt 2 * Real.exp (-δ ^ 2 / (8 * t)) * heatKernel (2 * t) z := by
  rw [heatKernel_eq_two ht z]
  have hsq : δ ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ hδ hz 2
  have he : Real.exp (-z ^ 2 / (8 * t)) ≤ Real.exp (-δ ^ 2 / (8 * t)) :=
    Real.exp_le_exp.mpr (by rw [div_le_div_iff_of_pos_right (by positivity)]; linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))
    (heatKernel_nonneg _ _)

/-- **Approximate identity in the sup norm.** For measurable `0 ≤ g ≤ B` with
`|x − y| < δ → |g x − g y| ≤ ε'`, and `t > 0`:
`|P_t g(x) − g(x)| ≤ ε' + B √2 e^{−δ²/(8t)}`. -/
theorem abs_heat_conv_sub_le {g : ℝ → ℝ} {B : ℝ} (hg0 : ∀ y, 0 ≤ g y) (hgB : ∀ y, g y ≤ B)
    {δ ε' : ℝ} (hδ : 0 < δ) (hε' : 0 ≤ ε') (hmod : ∀ x y, |x - y| < δ → |g x - g y| ≤ ε')
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |(∫⁻ y, hk t (x - y) * ENNReal.ofReal (g y)).toReal - g x|
      ≤ ε' + B * Real.sqrt 2 * Real.exp (-δ ^ 2 / (8 * t)) := by
  have hB : 0 ≤ B := (hg0 0).trans (hgB 0)
  have ht2 : 0 < 2 * t := by positivity
  have hη : 0 ≤ B * Real.sqrt 2 * Real.exp (-δ ^ 2 / (8 * t)) := by positivity
  have hfar : ∀ y, δ ≤ |x - y| → hk t (x - y) * ENNReal.ofReal B
      ≤ ENNReal.ofReal (B * Real.sqrt 2 * Real.exp (-δ ^ 2 / (8 * t))) * hk (2 * t) (x - y) := by
    intro y hy
    rw [hk, hk, ← ENNReal.ofReal_mul (heatKernel_nonneg _ _), ← ENNReal.ofReal_mul hη]
    apply ENNReal.ofReal_le_ofReal
    calc heatKernel t (x - y) * B
        ≤ (Real.sqrt 2 * Real.exp (-δ ^ 2 / (8 * t)) * heatKernel (2 * t) (x - y)) * B :=
          mul_le_mul_of_nonneg_right (heatKernel_le_far ht hδ.le hy) hB
      _ = _ := by ring
  have hup : ∀ y, hk t (x - y) * ENNReal.ofReal (g y)
      ≤ hk t (x - y) * ENNReal.ofReal (g x + ε')
        + ENNReal.ofReal (B * Real.sqrt 2 * Real.exp (-δ ^ 2 / (8 * t))) * hk (2 * t) (x - y) := by
    intro y
    by_cases hy : |x - y| < δ
    · have h1 : g y ≤ g x + ε' := by linarith [(abs_le.mp (hmod x y hy)).1]
      calc hk t (x - y) * ENNReal.ofReal (g y) ≤ hk t (x - y) * ENNReal.ofReal (g x + ε') := by
            gcongr
        _ ≤ _ := le_self_add
    · calc hk t (x - y) * ENNReal.ofReal (g y) ≤ hk t (x - y) * ENNReal.ofReal B := by
            gcongr; exact hgB y
        _ ≤ _ := hfar y (not_lt.mp hy)
        _ ≤ _ := le_add_self
  have hlow : ∀ y, hk t (x - y) * ENNReal.ofReal (g x)
      ≤ hk t (x - y) * ENNReal.ofReal (g y) + hk t (x - y) * ENNReal.ofReal ε'
        + ENNReal.ofReal (B * Real.sqrt 2 * Real.exp (-δ ^ 2 / (8 * t))) * hk (2 * t) (x - y) := by
    intro y
    by_cases hy : |x - y| < δ
    · have h1 : g x ≤ g y + ε' := by linarith [(abs_le.mp (hmod x y hy)).2]
      calc hk t (x - y) * ENNReal.ofReal (g x)
          ≤ hk t (x - y) * (ENNReal.ofReal (g y) + ENNReal.ofReal ε') := by
            gcongr; exact (ENNReal.ofReal_le_ofReal h1).trans ENNReal.ofReal_add_le
        _ = hk t (x - y) * ENNReal.ofReal (g y) + hk t (x - y) * ENNReal.ofReal ε' := mul_add _ _ _
        _ ≤ _ := le_self_add
    · calc hk t (x - y) * ENNReal.ofReal (g x) ≤ hk t (x - y) * ENNReal.ofReal B := by
            gcongr; exact hgB x
        _ ≤ _ := hfar y (not_lt.mp hy)
        _ ≤ _ := le_add_self
  set A := ∫⁻ y, hk t (x - y) * ENNReal.ofReal (g y) with hA
  have hAfin : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (heat_le t x fun y => ENNReal.ofReal_le_ofReal (hgB y))
  have hAup : A ≤ ENNReal.ofReal (g x + ε')
      + ENNReal.ofReal (B * Real.sqrt 2 * Real.exp (-δ ^ 2 / (8 * t))) := by
    calc A ≤ ∫⁻ y, (hk t (x - y) * ENNReal.ofReal (g x + ε')
          + ENNReal.ofReal (B * Real.sqrt 2 * Real.exp (-δ ^ 2 / (8 * t))) * hk (2 * t) (x - y)) :=
          lintegral_mono hup
      _ = _ := by
          rw [lintegral_add_left ((measurable_hk_sub t x).mul_const _),
            lintegral_mul_const _ (measurable_hk_sub t x),
            lintegral_const_mul _ (measurable_hk_sub _ x), lintegral_hk ht x, lintegral_hk ht2 x,
            one_mul, mul_one]
  have hAlow : ENNReal.ofReal (g x) ≤ A + ENNReal.ofReal
      (ε' + B * Real.sqrt 2 * Real.exp (-δ ^ 2 / (8 * t))) := by
    calc ENNReal.ofReal (g x) = ∫⁻ y, hk t (x - y) * ENNReal.ofReal (g x) := by
          rw [lintegral_mul_const _ (measurable_hk_sub t x), lintegral_hk ht x, one_mul]
      _ ≤ ∫⁻ y, (hk t (x - y) * ENNReal.ofReal (g y) + hk t (x - y) * ENNReal.ofReal ε'
          + ENNReal.ofReal (B * Real.sqrt 2 * Real.exp (-δ ^ 2 / (8 * t))) * hk (2 * t) (x - y)) :=
          lintegral_mono hlow
      _ = _ := by
          rw [lintegral_add_right _ ((measurable_hk_sub _ x).const_mul _),
            lintegral_add_right _ ((measurable_hk_sub t x).mul_const _),
            lintegral_mul_const _ (measurable_hk_sub t x),
            lintegral_const_mul _ (measurable_hk_sub _ x), lintegral_hk ht x, lintegral_hk ht2 x,
            one_mul, mul_one, add_assoc, ← ENNReal.ofReal_add hε' hη]
  have e1 := toReal_le_add_of_le hη ENNReal.ofReal_ne_top hAup
  have e2 := toReal_le_add_of_le (add_nonneg hε' hη) hAfin hAlow
  rw [ENNReal.toReal_ofReal (by linarith [hg0 x])] at e1
  rw [ENNReal.toReal_ofReal (hg0 x)] at e2
  rw [abs_le]
  constructor <;> linarith

/-- The higher Dyson terms are small: `∑_{N ≥ 1} A_N(s) ≤ M (e^{2s} − 1)`. -/
theorem tsum_dysonTerm_succ_le {V f : ℝ → ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M) (hV : ∀ y, V y ≤ 2)
    (hf : ∀ y, f y ≤ ENNReal.ofReal M) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    ∑' N, dysonTerm V f (N + 1) s x ≤ ENNReal.ofReal (M * (Real.exp (2 * s) - 1)) := by
  have hsum : HasSum (fun N : ℕ => M * ((2 * s) ^ (N + 1) / (N + 1).factorial))
      (M * (Real.exp (2 * s) - 1)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * s)
    rw [← Real.exp_eq_exp_ℝ] at h
    have h1 := (hasSum_nat_add_iff' 1).mpr h
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
    exact h1.mul_left M
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity) hsum.summable]
  exact tsum_le_tsum fun N => dysonTerm_le hM hV hf (N + 1) s hs x

/-- **The Dyson series is an approximate identity in the sup norm.** For `V ≤ 2`, measurable
`0 ≤ g ≤ B` with modulus `ε'` at scale `δ`, and `t > 0`:
`|e^{t(∂²+V)}g(x) − g(x)| ≤ ε' + B √2 e^{−δ²/(8t)} + B (e^{2t} − 1)`. -/
theorem abs_dysonSum_toReal_sub_le {V : ℝ → ℝ≥0∞} (hV2 : ∀ y, V y ≤ 2) {g : ℝ → ℝ} {B : ℝ}
    (hg0 : ∀ y, 0 ≤ g y) (hgB : ∀ y, g y ≤ B) {δ ε' : ℝ} (hδ : 0 < δ) (hε' : 0 ≤ ε')
    (hmod : ∀ x y, |x - y| < δ → |g x - g y| ≤ ε') {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |(dysonSum V (fun y => ENNReal.ofReal (g y)) t x).toReal - g x|
      ≤ ε' + B * Real.sqrt 2 * Real.exp (-δ ^ 2 / (8 * t)) + B * (Real.exp (2 * t) - 1) := by
  have hB : 0 ≤ B := (hg0 0).trans (hgB 0)
  have hgB' : ∀ y, ENNReal.ofReal (g y) ≤ ENNReal.ofReal B := fun y => ENNReal.ofReal_le_ofReal (hgB y)
  have h0 := abs_heat_conv_sub_le hg0 hgB hδ hε' hmod ht x
  have hR := tsum_dysonTerm_succ_le hB hV2 hgB' ht.le x
  have hA0fin : dysonTerm V (fun y => ENNReal.ofReal (g y)) 0 t x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (heat_le t x hgB')
  have hRfin : ∑' N, dysonTerm V (fun y => ENNReal.ofReal (g y)) (N + 1) t x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR
  have hR' := ENNReal.toReal_le_of_le_ofReal (by
    have : 0 ≤ Real.exp (2 * t) - 1 := by
      have := Real.add_one_le_exp (2 * t); linarith
    positivity) hR
  have hR0 := (ENNReal.toReal_nonneg :
    0 ≤ (∑' N, dysonTerm V (fun y => ENNReal.ofReal (g y)) (N + 1) t x).toReal)
  rw [dysonSum, tsum_eq_zero_add' CompleteLattice.summable, ENNReal.toReal_add hA0fin hRfin]
  rw [dysonTerm_zero] at hA0fin ⊢
  rw [abs_le] at h0 ⊢
  constructor <;> linarith [h0.1, h0.2]

/-- **Uniform approximation at small times** for signed data: for `‖c‖ ≤ 1`, measurable `f`,
`|f| ≤ B`, with modulus `ε'` at scale `δ`, and `t > 0`:
`|e^{tL_c} f(x) − f(x)| ≤ 2(ε' + B√2 e^{−δ²/(8t)} + B(e^{2t} − 1)) + (1 − e^{−t}) B`. -/
theorem abs_heatSGSigned_sub_le {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) {f : ℝ → ℝ} {B : ℝ}
    (hfB : ∀ y, |f y| ≤ B) {δ ε' : ℝ} (hδ : 0 < δ) (hε' : 0 ≤ ε')
    (hmod : ∀ x y, |x - y| < δ → |f x - f y| ≤ ε') {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |heatSGSigned t c f x - f x|
      ≤ 2 * (ε' + B * Real.sqrt 2 * Real.exp (-δ ^ 2 / (8 * t)) + B * (Real.exp (2 * t) - 1))
        + (1 - Real.exp (-t)) * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hfB 0)
  have hp := abs_dysonSum_toReal_sub_le (shiftedPot_le_two hc) (g := fun y => max (f y) 0)
    (fun y => le_max_right _ _) (fun y => max_le ((le_abs_self _).trans (hfB y)) hB) hδ hε'
    (fun a b hab => (abs_max_sub_max_le_abs _ _ _).trans (hmod a b hab)) ht x
  have hn := abs_dysonSum_toReal_sub_le (shiftedPot_le_two hc) (g := fun y => max (-f y) 0)
    (fun y => le_max_right _ _) (fun y => max_le ((neg_le_abs _).trans (hfB y)) hB) hδ hε'
    (fun a b hab => (abs_max_sub_max_le_abs _ _ _).trans (by
      rw [show -f a - -f b = -(f a - f b) by ring, abs_neg]; exact hmod a b hab)) ht x
  set η₁ := ε' + B * Real.sqrt 2 * Real.exp (-δ ^ 2 / (8 * t)) + B * (Real.exp (2 * t) - 1)
  set D₁ := (dysonSum (shiftedPot c) (fun y => ENNReal.ofReal (max (f y) 0)) t x).toReal
  set D₂ := (dysonSum (shiftedPot c) (fun y => ENNReal.ofReal (max (-f y) 0)) t x).toReal
  set e := Real.exp (-t) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hval : heatSGSigned t c f x - f x
      = e * (D₁ - max (f x) 0) - e * (D₂ - max (-f x) 0) + (e - 1) * (max (f x) 0 - max (-f x) 0) := by
    have := max_eq_max_neg_add (f x)
    unfold heatSGSigned heatSG
    rw [← he]
    linear_combination this
  have b1 : |e * (D₁ - max (f x) 0)| ≤ η₁ := by
    rw [abs_mul, abs_of_pos he0]
    exact (mul_le_of_le_one_left (abs_nonneg _) he1).trans hp
  have b2 : |e * (D₂ - max (-f x) 0)| ≤ η₁ := by
    rw [abs_mul, abs_of_pos he0]
    exact (mul_le_of_le_one_left (abs_nonneg _) he1).trans hn
  have b3 : |(e - 1) * (max (f x) 0 - max (-f x) 0)| ≤ (1 - e) * B := by
    rw [abs_mul, abs_of_nonpos (show e - 1 ≤ 0 by linarith), show max (f x) 0 - max (-f x) 0 = f x by
      linarith [max_eq_max_neg_add (f x)]]
    have h1 := hfB x
    have h2 : 0 ≤ 1 - e := by linarith
    nlinarith
  rw [hval]
  rw [abs_le] at b1 b2 b3 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

lemma tendsto_exp_neg_div_nhdsGT {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℝ => Real.exp (-δ ^ 2 / (8 * t))) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => -δ ^ 2 / 8 * t⁻¹) (𝓝[>] 0) atBot :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by have := sq_pos_of_pos hδ; linarith)
  refine Real.tendsto_exp_atBot.comp (h.congr fun t => ?_)
  ring

/-- **Strong continuity (`C₀`) in the uniform norm on `UC_b(ℝ)`**: for `‖c‖ ≤ 1` and `f ∈ UC_b`,
`e^{tL_c} f → f` as `t → 0⁺`. -/
theorem tendsto_heatSGUCb_zero {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) (f : ucb) :
    Tendsto (fun t : ℝ => heatSGUCb t c f) (𝓝[≥] 0) (𝓝 f) := by
  rw [tendsto_subtype_rng, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set F : ℝ →ᵇ ℝ := (f : ℝ →ᵇ ℝ) with hFdef
  set B := ‖F‖ with hBdef
  obtain ⟨δ, hδ, hFδ⟩ := Metric.uniformContinuous_iff.mp (mem_ucb.mp f.2) (ε / 8) (by positivity)
  have hmod : ∀ x y, |x - y| < δ → |F x - F y| ≤ ε / 8 := fun x y hxy => by
    have := hFδ (a := x) (b := y) (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at this
    exact this.le
  have h2 : Tendsto (fun t : ℝ => Real.exp (2 * t) - 1) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => Real.exp (2 * t) - 1) (𝓝 0) (𝓝 (Real.exp (2 * 0) - 1)) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun t : ℝ => 1 - Real.exp (-t)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => 1 - Real.exp (-t)) (𝓝 0) (𝓝 (1 - Real.exp (-0))) :=
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hlim := (((tendsto_exp_neg_div_nhdsGT hδ).const_mul (B * Real.sqrt 2)).add
    (h2.const_mul B)).const_mul 2 |>.add (h3.mul_const B)
  simp only [mul_zero, add_zero, zero_mul] at hlim
  obtain ⟨τ, hτ, hτη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (ε / 2) (by positivity)
  refine ⟨τ, hτ, fun {t} ht htτ => ?_⟩
  rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | ht0
  · simp only [heatSGUCb_zero, ContinuousLinearMap.id_apply]
    exact lt_of_eq_of_lt (dist_self _) hε
  have hη := hτη ht0 htτ
  rw [Real.dist_eq, sub_zero] at hη
  have hηlt := (abs_lt.mp hη).2
  have hbound : dist ((heatSGUCb t c f : ucb) : ℝ →ᵇ ℝ) F ≤ ε / 4 + (2 * (B * Real.sqrt 2 * Real.exp (-δ ^ 2 / (8 * t))
      + B * (Real.exp (2 * t) - 1)) + (1 - Real.exp (-t)) * B) := by
    have h0 : 0 ≤ ε / 4 + (2 * (B * Real.sqrt 2 * Real.exp (-δ ^ 2 / (8 * t))
        + B * (Real.exp (2 * t) - 1)) + (1 - Real.exp (-t)) * B) := by
      have hB : 0 ≤ B := norm_nonneg _
      have : 0 ≤ Real.exp (2 * t) - 1 := by
        have := Real.add_one_le_exp (2 * t); linarith
      have : 0 ≤ 1 - Real.exp (-t) := by
        have := Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0); linarith
      positivity
    refine (BoundedContinuousFunction.dist_le h0).mpr fun x => ?_
    rw [Real.dist_eq, heatSGUCb_apply ht0 hc]
    have := abs_heatSGSigned_sub_le hc (f := F) (fun y => abs_apply_le_norm F y) hδ
      (by positivity) hmod ht0 x
    linarith
  linarith

end StrongContinuity

end RemizovProblem30UCbSemigroup
