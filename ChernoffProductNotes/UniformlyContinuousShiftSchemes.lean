import Mathlib
import FracLap.WholeLine.FourierSemigroup
import FracLap.Core.C0Semigroup

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

/-!
# Uniformly continuous shift schemes on `ℝ →ᵇ ℝ`

Translation-type Chernoff functions on the Banach space of bounded continuous functions and on
its closed subspace `UC_b(ℝ)` of bounded uniformly continuous functions.

* **Translations.** `shiftOp h f = f(· + h)` is an isometry of `ℝ →ᵇ ℝ`; `UCb` is a closed
  subspace (`isClosed_UCb`), invariant under translations, and `T_h f → f` as `h → 0` **iff**
  `f ∈ UC_b(ℝ)` (`tendsto_shiftOp_iff`). The function `sin(x²)` is bounded continuous but not
  uniformly continuous, so translations are not strongly continuous on `C_b(ℝ)`
  (`shiftOp_not_strongly_continuous_Cb`).
* **Symmetric diffusion shift.** `remizovHeatShift a τ f = ½(f(·+a√(2τ)) + f(·−a√(2τ)))`:
  positivity, unitality, contraction, sharp defect `(a⁴τ²/6) M₄`, the Kapitza drift for variable
  `a`, the Fourier estimate `|(cos u)ⁿ − e^{−nu²/2}| ≤ (n/2)u⁴` and the `L²` rate `2t²/n`.
* **Four-term variable-coefficient shift** (Remizov):
  `S(t)f(x) = ¼f(x+2a(x)√t) + ¼f(x−2a(x)√t) + ½f(x+2b(x)t) + t c(x) f(x)`, a Chernoff function
  for `a²f'' + bf' + cf`; `‖S(t)‖ ≤ 1 + ‖c‖t ≤ e^{‖c‖t}`, invariance of `UC_b(ℝ)`, and uniform
  sup-norm tangency `(2/3)M₃‖a‖³t^{3/2} + M₂‖b‖²t²` (order `t²` for `C⁴` data).
* **Vedenin's three-point scheme.** `⅔f + ⅙f(x ± a√(6t))`: defect constant `1/15`
  (`vedenin_remizov_minus_one_fifteenth`, `vedenin_symbol_saturation`) and global mode-wise
  rate `(2/15)u³/n²` (`vedenin_global_rate`); Remizov's two-point scheme has defect `−1/6`.
* **Positivity barriers.** Two-point Hankel inequality `M₂² ≤ M₀M₄`, biharmonic no-go,
  the Sheng–Suzuki order barrier, and the finite-shift no-go theorem for the fractional
  Laplacian; Bochner subordination `B_μ = ∫ S(t) dμ(t)` of a contraction semigroup.

References: I. D. Remizov, Chernoff approximations of solutions of evolution equations with
variable coefficients; O. E. Galkin, I. D. Remizov, rates of Chernoff approximations;
A. V. Vedenin, I. D. Remizov, Math. Notes (2020); Q. Sheng, IMA J. Numer. Anal. 9 (1989);
M. Suzuki, J. Math. Phys. 32 (1991).
-/

open scoped NNReal
open Filter Topology

namespace ChernoffProductNotes.UniformShifts

section FunctionSpace
open Set BoundedContinuousFunction MeasureTheory FracLap

/-! ## Part I. Translations and the symmetric diffusion shift

### The translation (shift) operator on `ℝ →ᵇ ℝ` -/

/-- The translation `x ↦ x + h` as a continuous map on `ℝ`. -/
def shiftCM (h : ℝ) : C(ℝ, ℝ) := ⟨fun x => x + h, by fun_prop⟩

@[simp] theorem shiftCM_apply (h x : ℝ) : shiftCM h x = x + h := rfl

/-- The underlying linear map of the shift operator: `f ↦ f(· + h)`. -/
def shiftLM (h : ℝ) : (ℝ →ᵇ ℝ) →ₗ[ℝ] (ℝ →ᵇ ℝ) where
  toFun f := f.compContinuous (shiftCM h)
  map_add' f g := by ext x; simp [BoundedContinuousFunction.compContinuous_apply]
  map_smul' c f := by ext x; simp [BoundedContinuousFunction.compContinuous_apply]

/-- **Remizov translation operator** `shiftOp h : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ)`, `f ↦ f(· + h)`. -/
noncomputable def shiftOp (h : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous (shiftLM h) 1 (fun f => by
    rw [one_mul]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 (fun x => ?_)
    show ‖(f.compContinuous (shiftCM h)) x‖ ≤ ‖f‖
    rw [BoundedContinuousFunction.compContinuous_apply]
    exact f.norm_coe_le_norm _)

@[simp] theorem shiftOp_apply (h : ℝ) (f : ℝ →ᵇ ℝ) (x : ℝ) : (shiftOp h f) x = f (x + h) := rfl

/-- The shift operator is a contraction: `‖shiftOp h‖ ≤ 1`. -/
theorem norm_shiftOp_le_one (h : ℝ) : ‖shiftOp h‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- Composing opposite shifts is the identity (the shift is invertible). -/
theorem shiftOp_neg_shiftOp (h : ℝ) (f : ℝ →ᵇ ℝ) : shiftOp (-h) (shiftOp h f) = f := by
  ext x
  rw [shiftOp_apply, shiftOp_apply]
  congr 1
  ring

/-- **Isometry of the Remizov shift operator**: `‖shiftOp h f‖ = ‖f‖`. -/
theorem norm_shiftOp_apply (h : ℝ) (f : ℝ →ᵇ ℝ) : ‖shiftOp h f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · calc ‖shiftOp h f‖ ≤ ‖shiftOp h‖ * ‖f‖ := (shiftOp h).le_opNorm f
      _ ≤ 1 * ‖f‖ := by gcongr; exact norm_shiftOp_le_one _
      _ = ‖f‖ := one_mul _
  · calc ‖f‖ = ‖shiftOp (-h) (shiftOp h f)‖ := by rw [shiftOp_neg_shiftOp]
      _ ≤ ‖shiftOp (-h)‖ * ‖shiftOp h f‖ := (shiftOp (-h)).le_opNorm _
      _ ≤ 1 * ‖shiftOp h f‖ := by gcongr; exact norm_shiftOp_le_one _
      _ = ‖shiftOp h f‖ := one_mul _

/-! ### The symmetric Chernov–Remizov diffusion (heat-shift) operator -/

/-- **Chernov–Remizov symmetric diffusion operator**
`remizovHeatShift a τ : f ↦ ½(f(· + a√(2τ)) + f(· − a√(2τ)))`. -/
noncomputable def remizovHeatShift (a τ : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  (1 / 2 : ℝ) • (shiftOp (a * Real.sqrt (2 * τ)) + shiftOp (-(a * Real.sqrt (2 * τ))))

@[simp] theorem remizovHeatShift_apply (a τ : ℝ) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    (remizovHeatShift a τ f) x
      = (1 / 2) * (f (x + a * Real.sqrt (2 * τ)) + f (x - a * Real.sqrt (2 * τ))) := by
  simp only [remizovHeatShift, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    BoundedContinuousFunction.coe_smul, Pi.smul_apply, BoundedContinuousFunction.add_apply,
    shiftOp_apply, smul_eq_mul, sub_eq_add_neg]

/-- **Markov positivity**: the diffusion operator preserves pointwise nonnegativity. -/
theorem remizovHeatShift_nonneg (a τ : ℝ) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (x : ℝ) :
    0 ≤ (remizovHeatShift a τ f) x := by
  rw [remizovHeatShift_apply]
  have h1 := hf (x + a * Real.sqrt (2 * τ))
  have h2 := hf (x - a * Real.sqrt (2 * τ))
  linarith

/-- **Unitality (Markov)**: the diffusion operator fixes the constant function `1`. -/
theorem remizovHeatShift_one (a τ : ℝ) : remizovHeatShift a τ (1 : ℝ →ᵇ ℝ) = 1 := by
  ext x
  simp only [remizovHeatShift_apply, FunLike.coe_one, Pi.one_apply]
  norm_num

/-- **Contraction**: `‖remizovHeatShift a τ‖ ≤ 1`. -/
theorem norm_remizovHeatShift_le_one (a τ : ℝ) : ‖remizovHeatShift a τ‖ ≤ 1 := by
  unfold remizovHeatShift
  have hsmul := ContinuousLinearMap.opNorm_smul_le (1 / 2 : ℝ)
    (shiftOp (a * Real.sqrt (2 * τ)) + shiftOp (-(a * Real.sqrt (2 * τ))))
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)] at hsmul
  have h := norm_add_le (shiftOp (a * Real.sqrt (2 * τ))) (shiftOp (-(a * Real.sqrt (2 * τ))))
  have hA := norm_shiftOp_le_one (a * Real.sqrt (2 * τ))
  have hB := norm_shiftOp_le_one (-(a * Real.sqrt (2 * τ)))
  linarith

/-! ### Taylor's theorem: explicit third-order expansion with Lagrange remainder -/

/-- Order-1 Taylor expansion with second-derivative Lagrange remainder. -/
theorem taylor1 {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) {x y : ℝ} (hxy : x ≠ y) :
    ∃ ξ ∈ Set.uIoo x y,
      a y = a x + deriv a x * (y - x) + iteratedDeriv 2 a ξ * (y - x) ^ 2 / 2 := by
  obtain ⟨ξ, hξ, hEq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hxy ha.contDiffOn
  refine ⟨ξ, hξ, ?_⟩
  have hu : UniqueDiffOn ℝ (Set.uIcc x y) := uniqueDiffOn_uIcc hxy
  have hmem : x ∈ Set.uIcc x y := left_mem_uIcc
  rw [taylor_within_apply] at hEq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hEq
  rw [iteratedDerivWithin_eq_iteratedDeriv (n := 0) hu (ha.contDiffAt.of_le (by norm_num)) hmem,
      iteratedDerivWithin_eq_iteratedDeriv (n := 1) hu (ha.contDiffAt.of_le (by norm_num)) hmem]
    at hEq
  norm_num [Nat.factorial, iteratedDeriv_zero, iteratedDeriv_one, smul_eq_mul] at hEq
  linear_combination hEq

/-- Order-3 Taylor expansion with fourth-derivative Lagrange remainder. -/
theorem taylor3 {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {x y : ℝ} (hxy : x ≠ y) :
    ∃ ξ ∈ Set.uIoo x y,
      f y = f x + deriv f x * (y - x) + iteratedDeriv 2 f x / 2 * (y - x) ^ 2
        + iteratedDeriv 3 f x / 6 * (y - x) ^ 3 + iteratedDeriv 4 f ξ * (y - x) ^ 4 / 24 := by
  obtain ⟨ξ, hξ, hEq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hxy hf.contDiffOn
  refine ⟨ξ, hξ, ?_⟩
  have hu : UniqueDiffOn ℝ (Set.uIcc x y) := uniqueDiffOn_uIcc hxy
  have hmem : x ∈ Set.uIcc x y := left_mem_uIcc
  rw [taylor_within_apply] at hEq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hEq
  rw [iteratedDerivWithin_eq_iteratedDeriv (n := 0) hu (hf.contDiffAt.of_le (by norm_num)) hmem,
      iteratedDerivWithin_eq_iteratedDeriv (n := 1) hu (hf.contDiffAt.of_le (by norm_num)) hmem,
      iteratedDerivWithin_eq_iteratedDeriv (n := 2) hu (hf.contDiffAt.of_le (by norm_num)) hmem,
      iteratedDerivWithin_eq_iteratedDeriv (n := 3) hu (hf.contDiffAt.of_le (by norm_num)) hmem]
    at hEq
  norm_num [Nat.factorial, iteratedDeriv_zero, smul_eq_mul] at hEq
  linear_combination hEq

/-- **Sharp symmetric second-difference defect** with exact saturation constant.
For `f ∈ C⁴` with `|f⁗| ≤ M`, the symmetric difference matches the `½s² f''` term up to a
remainder of exact order `s⁴/24 · M` — the odd `s`, `s³` terms cancel identically. -/
theorem symmDefect {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {M : ℝ}
    (hb : ∀ y, |iteratedDeriv 4 f y| ≤ M) (x s : ℝ) :
    |(1 / 2) * (f (x + s) + f (x - s)) - f x - s ^ 2 / 2 * iteratedDeriv 2 f x|
      ≤ s ^ 4 / 24 * M := by
  rcases eq_or_ne s 0 with hs | hs
  · subst hs
    have hz : (1:ℝ) / 2 * (f (x + 0) + f (x - 0)) - f x - (0:ℝ) ^ 2 / 2 * iteratedDeriv 2 f x = 0 := by
      simp only [add_zero, sub_zero]; ring
    rw [hz, abs_zero]; simp
  · have hneP : x ≠ x + s := by intro h; exact hs (by linarith)
    have hneM : x ≠ x - s := by intro h; exact hs (by linarith)
    obtain ⟨xip, _, hP⟩ := taylor3 hf hneP
    obtain ⟨xim, _, hM2⟩ := taylor3 hf hneM
    have key : (1 / 2) * (f (x + s) + f (x - s)) - f x - s ^ 2 / 2 * iteratedDeriv 2 f x
        = (iteratedDeriv 4 f xip + iteratedDeriv 4 f xim) * s ^ 4 / 48 := by
      rw [hP, hM2]; ring
    have habs : |iteratedDeriv 4 f xip + iteratedDeriv 4 f xim| ≤ M + M :=
      (abs_add_le _ _).trans (add_le_add (hb xip) (hb xim))
    rw [key, abs_div, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ s ^ 4 by positivity),
        show |(48:ℝ)| = 48 by norm_num]
    calc |iteratedDeriv 4 f xip + iteratedDeriv 4 f xim| * s ^ 4 / 48
        ≤ (M + M) * s ^ 4 / 48 := by gcongr
      _ = s ^ 4 / 24 * M := by ring

/-- **Operator-level sharp Taylor defect** for `remizovHeatShift` with exact saturation
coefficient `(a⁴ τ² / 6)`: for `f : ℝ →ᵇ ℝ` whose coercion is `C⁴` with `|f⁗| ≤ M`,
`|remizovHeatShift a τ f − f − a²τ f''| ≤ (a⁴ τ² / 6) · M`. -/
theorem remizovHeatShift_taylor_defect (a τ : ℝ) (hτ : 0 ≤ τ) (f : ℝ →ᵇ ℝ)
    (hf : ContDiff ℝ 4 (⇑f)) {M : ℝ} (hM : ∀ y, |iteratedDeriv 4 (⇑f) y| ≤ M) (x : ℝ) :
    |(remizovHeatShift a τ f) x - f x - a ^ 2 * τ * iteratedDeriv 2 (⇑f) x|
      ≤ a ^ 4 * τ ^ 2 / 6 * M := by
  have hσ : Real.sqrt (2 * τ) ^ 2 = 2 * τ := Real.sq_sqrt (by linarith)
  rw [remizovHeatShift_apply]
  have hbound := symmDefect hf hM x (a * Real.sqrt (2 * τ))
  have e1 : (a * Real.sqrt (2 * τ)) ^ 2 / 2 = a ^ 2 * τ := by
    rw [mul_pow, hσ]; ring
  have e2 : (a * Real.sqrt (2 * τ)) ^ 4 / 24 = a ^ 4 * τ ^ 2 / 6 := by
    have h4 : (a * Real.sqrt (2 * τ)) ^ 4 = ((a * Real.sqrt (2 * τ)) ^ 2) ^ 2 := by ring
    rw [h4, mul_pow, hσ]; ring
  rw [← e1, ← e2]
  exact hbound

/-! ### Variable `a(x)`: the irremovable ponderomotive Kapitza–Chernoff drift -/

/-- **Ponderomotive Kapitza–Chernoff drift.**
For variable `a ∈ C²` the there-and-back two-step map
`Φ_σ x = (x + a(x)σ) − a(x + a(x)σ)·σ` does **not** return to `x`: it exhibits an irremovable
drift `−a(x)·a'(x)·σ²` (the ponderomotive gradient `∇(½a²)`).  Equivalently, the Itô–Stratonovich
shift that subtracts the drift leaves only an `O(σ³)` residual:
`|Φ_σ x − x + a(x)a'(x)σ²| ≤ M (a x)² / 2 · |σ|³`. -/
theorem kapitza_ponderomotive_drift {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) {M : ℝ}
    (hM : ∀ y, |iteratedDeriv 2 a y| ≤ M) (x σ : ℝ) :
    |((x + a x * σ) - a (x + a x * σ) * σ) - x + a x * deriv a x * σ ^ 2|
      ≤ M * (a x) ^ 2 / 2 * |σ| ^ 3 := by
  by_cases h0 : a x * σ = 0
  · rcases mul_eq_zero.mp h0 with hax | hσ
    · have hz : x + a x * σ = x := by rw [hax]; ring
      rw [hz, hax]; simp
    · subst hσ; simp
  · have hxy : x ≠ x + a x * σ := by intro h; exact h0 (by linarith)
    obtain ⟨ξ, _, hξEq⟩ := taylor1 ha hxy
    have key : ((x + a x * σ) - a (x + a x * σ) * σ) - x + a x * deriv a x * σ ^ 2
        = -(iteratedDeriv 2 a ξ * (a x) ^ 2 * σ ^ 3) / 2 := by
      rw [hξEq]; ring
    rw [key, abs_div, abs_neg, abs_mul, abs_mul,
        abs_of_nonneg (show (0:ℝ) ≤ (a x) ^ 2 by positivity), abs_pow,
        show |(2:ℝ)| = 2 by norm_num]
    calc |iteratedDeriv 2 a ξ| * (a x) ^ 2 * |σ| ^ 3 / 2
        ≤ M * (a x) ^ 2 * |σ| ^ 3 / 2 := by gcongr; exact hM ξ
      _ = M * (a x) ^ 2 / 2 * |σ| ^ 3 := by ring

/-- The ponderomotive drift coefficient `a(x)·a'(x) = ∇(½a²)` is **strictly positive** at a
explicit witness (`a = sin`, `x = π/4`), so the Kapitza drift is irremovable (non-vacuous). -/
theorem kapitza_drift_sign_witness :
    Real.sin (Real.pi / 4) * deriv Real.sin (Real.pi / 4) = 1 / 2 ∧
      0 < Real.sin (Real.pi / 4) * deriv Real.sin (Real.pi / 4) := by
  have hcoeff : Real.sin (Real.pi / 4) * deriv Real.sin (Real.pi / 4) = 1 / 2 := by
    rw [Real.deriv_sin, Real.sin_pi_div_four, Real.cos_pi_div_four,
      div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  exact ⟨hcoeff, by rw [hcoeff]; norm_num⟩

/-- An explicit non-vacuous instance of the ponderomotive drift bound at `a = sin`
(`|a''| = |sin| ≤ 1`). -/
theorem kapitza_sin_instance (x σ : ℝ) :
    |((x + Real.sin x * σ) - Real.sin (x + Real.sin x * σ) * σ) - x
        + Real.sin x * deriv Real.sin x * σ ^ 2|
      ≤ 1 * (Real.sin x) ^ 2 / 2 * |σ| ^ 3 := by
  have h2 : iteratedDeriv 2 Real.sin = fun y => -Real.sin y := by
    funext y
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos]
  refine kapitza_ponderomotive_drift (Real.contDiff_sin.of_le le_top) (fun y => ?_) x σ
  rw [h2]
  simp only [abs_neg]
  exact Real.abs_sin_le_one y

/-! ### The universal Fourier-symbol estimate for the heat-semigroup limit

The Plancherel-side convergence of the iterated Remizov shift to the heat semigroup rests on a
single **universal real-analytic inequality**, valid for *all* `u : ℝ` and `n ≥ 1`:

  `|(cos u)ⁿ − e^{−n u²/2}| ≤ (n/2) · u⁴`.

With `u = 2π ξ √(2τ)` and `τ = t/n` this is exactly the symbol estimate
`|cos(2πξ√(2t/n))ⁿ − e^{−t(2πξ)²}| ≤ 2 (2πξ)⁴ t²/n`, which (divided by `1 + (2πξ)⁴`) gives the
`O(t²/n)` operator bound on `FracLap`'s `L²(ℝ; ℂ)` Fourier multiplier (Section 6). -/

/-- **Sharp fourth-order Taylor control of `cos`**, valid for *all* `u : ℝ`:
`|cos u − (1 − u²/2)| ≤ u⁴/24`.  Proved from `taylor3` with the Lagrange remainder
`iteratedDeriv 4 cos ξ` bounded by `1`. -/
theorem cos_quartic (u : ℝ) : |Real.cos u - (1 - u ^ 2 / 2)| ≤ u ^ 4 / 24 := by
  rcases eq_or_ne u 0 with h | h
  · subst h; norm_num
  · have hne : (0 : ℝ) ≠ u := fun hh => h hh.symm
    obtain ⟨ξ, _, hEq⟩ := taylor3 (Real.contDiff_cos.of_le le_top) hne
    have e1 : deriv Real.cos 0 = 0 := by rw [Real.deriv_cos]; simp
    have e2 : iteratedDeriv 2 Real.cos 0 = -1 := by
      have h2 := Real.iteratedDeriv_even_cos 1
      rw [show (2 : ℕ) = 2 * 1 from rfl, h2]; simp
    have e3 : iteratedDeriv 3 Real.cos 0 = 0 := by
      have h3 := Real.iteratedDeriv_odd_cos 1
      rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, h3]; simp
    rw [Real.cos_zero, e1, e2, e3] at hEq
    have hr := Real.abs_iteratedDeriv_cos_le_one 4 ξ
    have key : Real.cos u - (1 - u ^ 2 / 2) = iteratedDeriv 4 Real.cos ξ * u ^ 4 / 24 := by
      rw [hEq]; ring
    rw [key, abs_div, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ u ^ 4 by positivity),
      show |(24 : ℝ)| = 24 by norm_num]
    calc |iteratedDeriv 4 Real.cos ξ| * u ^ 4 / 24 ≤ 1 * u ^ 4 / 24 := by gcongr
      _ = u ^ 4 / 24 := by ring

/-- Quadratic upper control of `e^{−x}` for `x ≥ 0`: `e^{−x} ≤ 1 − x + x²/2`, from `taylor1`
with Lagrange remainder `e^{−ξ} ≤ 1`. -/
theorem exp_neg_quad_upper (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h]; simp
  · have hne : (0 : ℝ) ≠ x := ne_of_lt h
    have hgC : ContDiff ℝ 2 (fun t => Real.exp (-t)) :=
      Real.contDiff_exp.comp (contDiff_neg.of_le le_top)
    obtain ⟨ξ, hξ, hEq⟩ := taylor1 (a := fun t => Real.exp (-t)) hgC hne
    have hderiv : ∀ t, deriv (fun t => Real.exp (-t)) t = -Real.exp (-t) := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => -s) (-1 : ℝ) t := (hasDerivAt_id t).neg
      have hcomp : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * -1) t :=
        (Real.hasDerivAt_exp (-t)).comp t h1
      simpa using hcomp.deriv
    have hd0 : deriv (fun t => Real.exp (-t)) 0 = -1 := by rw [hderiv 0]; simp
    have hidd2 : iteratedDeriv 2 (fun t => Real.exp (-t)) ξ = Real.exp (-ξ) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hfun : deriv (fun t => Real.exp (-t)) = fun t => -Real.exp (-t) := funext hderiv
      rw [hfun]
      have h1 : HasDerivAt (fun s : ℝ => -s) (-1 : ℝ) ξ := (hasDerivAt_id ξ).neg
      have hcomp : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-ξ) * -1) ξ :=
        (Real.hasDerivAt_exp (-ξ)).comp ξ h1
      have h2 : HasDerivAt (fun s => -Real.exp (-s)) (-(Real.exp (-ξ) * -1)) ξ := hcomp.neg
      simpa using h2.deriv
    rw [hd0, hidd2] at hEq
    simp only [neg_zero, Real.exp_zero] at hEq
    have hξ0 : 0 ≤ ξ := by
      have hmem : ξ ∈ Set.Ioo (0 : ℝ) x := by
        simpa [Set.uIoo, min_eq_left h.le, max_eq_right h.le] using hξ
      exact hmem.1.le
    have hexpξ : Real.exp (-ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [hEq, hexpξ, sq_nonneg x, Real.exp_pos (-ξ)]

/-- Linear lower control of `e^{−x}`: `1 − x ≤ e^{−x}` (from `Real.add_one_le_exp`). -/
theorem one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  have := Real.add_one_le_exp (-x); linarith

/-- **Universal symbol closeness**: `|cos u − e^{−u²/2}| ≤ u⁴/8` for all `u : ℝ`.
Both `cos u` and `e^{−u²/2}` lie in the window `[1 − u²/2, 1 − u²/2 + u⁴/8]`. -/
theorem abs_cos_sub_exp_le (u : ℝ) :
    |Real.cos u - Real.exp (-u ^ 2 / 2)| ≤ u ^ 4 / 8 := by
  have hcos := cos_quartic u
  rw [abs_le] at hcos
  have hcosL : 1 - u ^ 2 / 2 ≤ Real.cos u := Real.one_sub_sq_div_two_le_cos
  have hx : (0 : ℝ) ≤ u ^ 2 / 2 := by positivity
  have hEU := exp_neg_quad_upper (u ^ 2 / 2) hx
  have hEL := one_sub_le_exp_neg (u ^ 2 / 2)
  have harg : -(u ^ 2 / 2) = -u ^ 2 / 2 := by ring
  rw [harg] at hEU hEL
  have hEU' : Real.exp (-u ^ 2 / 2) ≤ 1 - u ^ 2 / 2 + u ^ 4 / 8 := by
    have : (u ^ 2 / 2) ^ 2 / 2 = u ^ 4 / 8 := by ring
    linarith [hEU, this.le, this.ge]
  rw [abs_le]
  constructor <;> nlinarith [hcos.1, hcos.2, hcosL, hEL, hEU']

/-- Power telescoping on `[−1,1]`: if `|a|, |b| ≤ 1` then `|aⁿ − bⁿ| ≤ n·|a − b|`. -/
theorem pow_telescope (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (n : ℕ) :
    |a ^ n - b ^ n| ≤ (n : ℝ) * |a - b| := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hbk : |b ^ k| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg b) hb
    have heq : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    calc |a ^ (k + 1) - b ^ (k + 1)|
        = |a * (a ^ k - b ^ k) + (a - b) * b ^ k| := by rw [heq]
      _ ≤ |a * (a ^ k - b ^ k)| + |(a - b) * b ^ k| := abs_add_le _ _
      _ = |a| * |a ^ k - b ^ k| + |a - b| * |b ^ k| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ((k : ℝ) * |a - b|) + |a - b| * 1 := by
            have t1 : |a| * |a ^ k - b ^ k| ≤ 1 * ((k : ℝ) * |a - b|) :=
              mul_le_mul ha ih (abs_nonneg _) (by norm_num)
            have t2 : |a - b| * |b ^ k| ≤ |a - b| * 1 :=
              mul_le_mul_of_nonneg_left hbk (abs_nonneg _)
            linarith
      _ = ((k : ℝ) + 1) * |a - b| := by ring
      _ = ((k + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

/-- **The universal Fourier-symbol estimate** (the analytic heart of the `L²` heat-semigroup
limit): for all `u : ℝ` and `n ≥ 1`,
`|(cos u)ⁿ − e^{−n u²/2}| ≤ (n/2) · u⁴`.

For `|u| ≤ π/2` both `cos u` and `e^{−u²/2}` lie in `[0,1]`, so `pow_telescope` plus
`abs_cos_sub_exp_le` give `n·u⁴/8 ≤ (n/2)u⁴`; for `|u| > π/2` the left side is `≤ 2` while
`u⁴ ≥ (3/2)⁴ > 4` forces the right side `≥ 2` (using `Real.pi_gt_three`). -/
theorem abs_cos_pow_sub_exp_le (u : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    |Real.cos u ^ n - Real.exp (-(n : ℝ) * u ^ 2 / 2)| ≤ (n : ℝ) / 2 * u ^ 4 := by
  by_cases hu : |u| ≤ Real.pi / 2
  · have hexp_pow : Real.exp (-(n : ℝ) * u ^ 2 / 2) = Real.exp (-u ^ 2 / 2) ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp_pow]
    have hbnd := abs_le.mp hu
    have hcos0 : 0 ≤ Real.cos u :=
      Real.cos_nonneg_of_mem_Icc ⟨hbnd.1, hbnd.2⟩
    have hcos1 : Real.cos u ≤ 1 := Real.cos_le_one u
    have hexp0 : 0 ≤ Real.exp (-u ^ 2 / 2) := (Real.exp_pos _).le
    have hexp1 : Real.exp (-u ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
    have htel := pow_telescope (Real.cos u) (Real.exp (-u ^ 2 / 2))
      (by rw [abs_of_nonneg hcos0]; exact hcos1)
      (by rw [abs_of_nonneg hexp0]; exact hexp1) n
    have hsym := abs_cos_sub_exp_le u
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    calc |Real.cos u ^ n - Real.exp (-u ^ 2 / 2) ^ n|
        ≤ (n : ℝ) * |Real.cos u - Real.exp (-u ^ 2 / 2)| := htel
      _ ≤ (n : ℝ) * (u ^ 4 / 8) := by gcongr
      _ ≤ (n : ℝ) / 2 * u ^ 4 := by nlinarith [hn0, sq_nonneg (u ^ 2)]
  · rw [not_le] at hu
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hu32 : (3 : ℝ) / 2 < |u| := by linarith
    have habs2 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    have hu4 : (4 : ℝ) ≤ u ^ 4 := by
      have hv2 : (9 : ℝ) / 4 ≤ |u| ^ 2 := by nlinarith [hu32, abs_nonneg u]
      have hid : u ^ 4 = (|u| ^ 2) ^ 2 := by rw [← habs2]; ring
      nlinarith [hv2, hid]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrhs : (2 : ℝ) ≤ (n : ℝ) / 2 * u ^ 4 := by nlinarith [hu4, hn1]
    have hcosn : |Real.cos u ^ n| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one u)
    have harg : -(n : ℝ) * u ^ 2 / 2 ≤ 0 := by
      have : 0 ≤ (n : ℝ) * u ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg u)
      linarith
    have hexpn : |Real.exp (-(n : ℝ) * u ^ 2 / 2)| ≤ 1 := by
      rw [abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr harg
    have hlhs : |Real.cos u ^ n - Real.exp (-(n : ℝ) * u ^ 2 / 2)| ≤ 2 := by
      have htri := abs_add_le (Real.cos u ^ n) (-Real.exp (-(n : ℝ) * u ^ 2 / 2))
      rw [← sub_eq_add_neg, abs_neg] at htri
      linarith [htri, hcosn, hexpn]
    linarith

/-! ### The `L²(ℝ; ℂ)` operator-norm convergence to the heat operator

Packaging `abs_cos_pow_sub_exp_le` through `FracLap.WholeLine.FourierSemigroup`'s Fourier-
multiplier calculus (`fourierMultiplier`, `fourierMultiplier_comp`, `fourierMultiplier_sub`,
`opNorm_fourierMultiplier_le`, `norm_toLpTop_le`): substituting `u = 2π ξ √(2t/n)` turns the
universal estimate into the Plancherel symbol bound `2 (2πξ)⁴ t²/n`, and dividing by the
bi-Laplacian smoother `1/(1 + (2πξ)⁴)` gives the uniform bound `2 t²/n`. -/

/-- Congruence for `toLpTop`: equal symbols give equal `L^∞` elements. -/
theorem toLpTop_congr {m m' : ℝ → ℂ} (hm : AEStronglyMeasurable m volume)
    {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hb : ∀ ξ, ‖m ξ‖ ≤ C) (hm' : AEStronglyMeasurable m' volume) (hb' : ∀ ξ, ‖m' ξ‖ ≤ C')
    (h : m = m') : toLpTop hm hC hb = toLpTop hm' hC' hb' := by
  subst h; rfl

/-- Fourier symbol `cos(2πξ√(2τ))` of the Remizov shift. -/
noncomputable def cosSym (τ : ℝ) : ℝ → ℂ :=
  fun ξ => (Real.cos (2 * Real.pi * ξ * Real.sqrt (2 * τ)) : ℂ)
/-- Fourier symbol `e^{−t(2πξ)²}` of the heat operator. -/
noncomputable def heatSym (t : ℝ) : ℝ → ℂ :=
  fun ξ => (Real.exp (-t * (2 * Real.pi * ξ) ^ 2) : ℂ)
/-- Fourier symbol `1/(1+(2πξ)⁴)` of the bi-Laplacian smoother. -/
noncomputable def smoothSym : ℝ → ℂ :=
  fun ξ => (((1 + (2 * Real.pi * ξ) ^ 4)⁻¹ : ℝ) : ℂ)

theorem cosSym_aesm (τ : ℝ) : AEStronglyMeasurable (cosSym τ) volume := by
  unfold cosSym; fun_prop
theorem heatSym_aesm (t : ℝ) : AEStronglyMeasurable (heatSym t) volume := by
  unfold heatSym; fun_prop
theorem smoothSym_aesm : AEStronglyMeasurable smoothSym volume := by
  unfold smoothSym
  have hden : Continuous (fun ξ : ℝ => 1 + (2 * Real.pi * ξ) ^ 4) := by fun_prop
  have hne : ∀ ξ : ℝ, (1 + (2 * Real.pi * ξ) ^ 4) ≠ 0 := fun ξ => by positivity
  exact (Complex.continuous_ofReal.comp (hden.inv₀ hne)).aestronglyMeasurable

theorem cosSym_bound (τ : ℝ) : ∀ ξ, ‖cosSym τ ξ‖ ≤ 1 := by
  intro ξ; unfold cosSym; rw [Complex.norm_real]; exact Real.abs_cos_le_one _
theorem heatSym_bound (t : ℝ) (ht : 0 ≤ t) : ∀ ξ, ‖heatSym t ξ‖ ≤ 1 := by
  intro ξ; unfold heatSym
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (2 * Real.pi * ξ)])
theorem smoothSym_bound : ∀ ξ, ‖smoothSym ξ‖ ≤ 1 := by
  intro ξ; unfold smoothSym
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : (1 : ℝ) ≤ 1 + (2 * Real.pi * ξ) ^ 4 :=
    le_add_of_nonneg_right (by positivity)
  exact (inv_le_one₀ (by positivity)).mpr h1

/-- The iterated Remizov Fourier shift as a Fourier multiplier (symbol `cos(2πξ√(2τ))`). -/
noncomputable def remizovFourierShift (τ : ℝ) : L2C →L[ℝ] L2C :=
  fourierMultiplier (toLpTop (cosSym_aesm τ) zero_le_one (cosSym_bound τ))
/-- The heat operator as a Fourier multiplier (symbol `e^{−t(2πξ)²}`). -/
noncomputable def heatFourierOp (t : ℝ) (ht : 0 ≤ t) : L2C →L[ℝ] L2C :=
  fourierMultiplier (toLpTop (heatSym_aesm t) zero_le_one (heatSym_bound t ht))
/-- The bi-Laplacian smoother `1/(1+(2πξ)⁴)` as a Fourier multiplier. -/
noncomputable def smoother : L2C →L[ℝ] L2C :=
  fourierMultiplier (toLpTop smoothSym_aesm zero_le_one smoothSym_bound)

/-- Power of a contraction Fourier multiplier is the multiplier of the `n`-th power symbol. -/
theorem fm_pow {m : ℝ → ℂ} (hm : AEStronglyMeasurable m volume) (hb : ∀ ξ, ‖m ξ‖ ≤ 1) (n : ℕ) :
    ∃ (hmn : AEStronglyMeasurable (fun ξ => m ξ ^ n) volume) (hbn : ∀ ξ, ‖m ξ ^ n‖ ≤ 1),
      (fourierMultiplier (toLpTop hm zero_le_one hb)) ^ n
        = fourierMultiplier (toLpTop hmn zero_le_one hbn) := by
  induction n with
  | zero =>
    refine ⟨hm.pow 0, fun ξ => by simp, ?_⟩
    rw [pow_zero]
    show ContinuousLinearMap.id ℝ L2C = _
    rw [← fourierMultiplier_one]
    congr 1
  | succ k ih =>
    obtain ⟨hmk, hbk, hEk⟩ := ih
    have hbkp : ∀ ξ, ‖m ξ ^ (k + 1)‖ ≤ 1 := fun ξ => by
      simp only [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb ξ)
    refine ⟨hm.pow (k + 1), hbkp, ?_⟩
    rw [pow_succ, hEk]
    exact fourierMultiplier_comp hmk zero_le_one hbk hm zero_le_one hb
      (hm.pow (k + 1)) zero_le_one hbkp (fun ξ => (pow_succ (m ξ) k).symm)

/-- **The `L²(ℝ; ℂ)` `O(t²/n)` heat-semigroup limit.**
For `t ≥ 0`, `n ≥ 1` and any `g : L²(ℝ; ℂ)`, the iterated Remizov Fourier shift applied to the
bi-Laplacian-smoothed vector `smoother g` converges to the heat operator at the sharp rate
`‖(remizovFourierShift (t/n))ⁿ (smoother g) − heatFourierOp t (smoother g)‖ ≤ (2 t²/n) ‖g‖`,
assembled from `abs_cos_pow_sub_exp_le` via the `FracLap` Fourier-multiplier calculus. -/
theorem remizovHeatShift_L2_converges_to_heat
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : 1 ≤ n) (g : L2C) :
    ‖((remizovFourierShift (t / n)) ^ n) (smoother g) - (heatFourierOp t ht) (smoother g)‖
      ≤ (2 * t ^ 2 / n) * ‖g‖ := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  obtain ⟨hcN_m, hcN_b, hpow⟩ := fm_pow (cosSym_aesm (t / n)) (cosSym_bound (t / n)) n
  have hprodC_m : AEStronglyMeasurable (fun ξ => cosSym (t / n) ξ ^ n * smoothSym ξ) volume :=
    hcN_m.mul smoothSym_aesm
  have hprodC_b : ∀ ξ, ‖cosSym (t / n) ξ ^ n * smoothSym ξ‖ ≤ 1 := fun ξ => by
    rw [norm_mul]
    exact (mul_le_mul (hcN_b ξ) (smoothSym_bound ξ) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hprodH_m : AEStronglyMeasurable (fun ξ => heatSym t ξ * smoothSym ξ) volume :=
    (heatSym_aesm t).mul smoothSym_aesm
  have hprodH_b : ∀ ξ, ‖heatSym t ξ * smoothSym ξ‖ ≤ 1 := fun ξ => by
    rw [norm_mul]
    exact (mul_le_mul (heatSym_bound t ht ξ) (smoothSym_bound ξ) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hC2 : (0 : ℝ) ≤ 2 * t ^ 2 / n := by positivity
  have hdiff_m :
      AEStronglyMeasurable
        (fun ξ => cosSym (t / n) ξ ^ n * smoothSym ξ - heatSym t ξ * smoothSym ξ) volume :=
    hprodC_m.sub hprodH_m
  have hdiff_b : ∀ ξ, ‖cosSym (t / n) ξ ^ n * smoothSym ξ - heatSym t ξ * smoothSym ξ‖
      ≤ 2 * t ^ 2 / n := by
    intro ξ
    have hWnn : (0 : ℝ) ≤ (2 * Real.pi * ξ) ^ 4 := by positivity
    have hden : (0 : ℝ) < 1 + (2 * Real.pi * ξ) ^ 4 := by positivity
    have hs : (Real.sqrt (2 * (t / n))) ^ 2 = 2 * (t / n) := Real.sq_sqrt (by positivity)
    have hfac : cosSym (t / n) ξ ^ n * smoothSym ξ - heatSym t ξ * smoothSym ξ
        = (cosSym (t / n) ξ ^ n - heatSym t ξ) * smoothSym ξ := by ring
    rw [hfac, norm_mul]
    have hcoe : cosSym (t / n) ξ ^ n - heatSym t ξ
        = ((Real.cos (2 * Real.pi * ξ * Real.sqrt (2 * (t / n))) ^ n
              - Real.exp (-t * (2 * Real.pi * ξ) ^ 2)) : ℝ) := by
      simp only [cosSym, heatSym]; push_cast; ring
    have hexp : Real.exp (-t * (2 * Real.pi * ξ) ^ 2)
        = Real.exp (-(n : ℝ) * (2 * Real.pi * ξ * Real.sqrt (2 * (t / n))) ^ 2 / 2) := by
      congr 1
      rw [show (2 * Real.pi * ξ * Real.sqrt (2 * (t / n))) ^ 2
            = (2 * Real.pi * ξ) ^ 2 * (Real.sqrt (2 * (t / n))) ^ 2 by ring, hs]
      field_simp
    rw [hcoe, Complex.norm_real, hexp]
    have hbnd := abs_cos_pow_sub_exp_le (2 * Real.pi * ξ * Real.sqrt (2 * (t / n))) n hn
    have hU4 : (n : ℝ) / 2 * (2 * Real.pi * ξ * Real.sqrt (2 * (t / n))) ^ 4
        = (2 * t ^ 2 / n) * (2 * Real.pi * ξ) ^ 4 := by
      rw [show (2 * Real.pi * ξ * Real.sqrt (2 * (t / n))) ^ 4
            = (2 * Real.pi * ξ) ^ 4 * ((Real.sqrt (2 * (t / n))) ^ 2) ^ 2 by ring, hs]
      field_simp
    have hnum :
        |Real.cos (2 * Real.pi * ξ * Real.sqrt (2 * (t / n))) ^ n
            - Real.exp (-(n : ℝ) * (2 * Real.pi * ξ * Real.sqrt (2 * (t / n))) ^ 2 / 2)|
          ≤ (2 * t ^ 2 / n) * (2 * Real.pi * ξ) ^ 4 := by rw [← hU4]; exact hbnd
    have hsm : ‖smoothSym ξ‖ = (1 + (2 * Real.pi * ξ) ^ 4)⁻¹ := by
      simp only [smoothSym]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hsm]
    have hle : (2 * Real.pi * ξ) ^ 4 * (1 + (2 * Real.pi * ξ) ^ 4)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hden]; linarith
    calc |Real.cos (2 * Real.pi * ξ * Real.sqrt (2 * (t / n))) ^ n
            - Real.exp (-(n : ℝ) * (2 * Real.pi * ξ * Real.sqrt (2 * (t / n))) ^ 2 / 2)|
          * (1 + (2 * Real.pi * ξ) ^ 4)⁻¹
        ≤ ((2 * t ^ 2 / n) * (2 * Real.pi * ξ) ^ 4) * (1 + (2 * Real.pi * ξ) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = (2 * t ^ 2 / n) * ((2 * Real.pi * ξ) ^ 4 * (1 + (2 * Real.pi * ξ) ^ 4)⁻¹) := by ring
      _ ≤ (2 * t ^ 2 / n) * 1 := mul_le_mul_of_nonneg_left hle hC2
      _ = 2 * t ^ 2 / n := mul_one _
  have hA : ((remizovFourierShift (t / n)) ^ n) (smoother g)
      = fourierMultiplier (toLpTop hprodC_m zero_le_one hprodC_b) g := by
    show ((fourierMultiplier (toLpTop (cosSym_aesm (t / n)) zero_le_one (cosSym_bound (t / n)))) ^ n)
          (fourierMultiplier (toLpTop smoothSym_aesm zero_le_one smoothSym_bound) g) = _
    rw [hpow, ← ContinuousLinearMap.comp_apply,
      fourierMultiplier_comp hcN_m zero_le_one hcN_b smoothSym_aesm zero_le_one smoothSym_bound
        hprodC_m zero_le_one hprodC_b (fun ξ => rfl)]
  have hB : (heatFourierOp t ht) (smoother g)
      = fourierMultiplier (toLpTop hprodH_m zero_le_one hprodH_b) g := by
    show (fourierMultiplier (toLpTop (heatSym_aesm t) zero_le_one (heatSym_bound t ht)))
          (fourierMultiplier (toLpTop smoothSym_aesm zero_le_one smoothSym_bound) g) = _
    rw [← ContinuousLinearMap.comp_apply,
      fourierMultiplier_comp (heatSym_aesm t) zero_le_one (heatSym_bound t ht)
        smoothSym_aesm zero_le_one smoothSym_bound
        hprodH_m zero_le_one hprodH_b (fun ξ => rfl)]
  rw [hA, hB, ← ContinuousLinearMap.sub_apply,
    fourierMultiplier_sub hprodC_m zero_le_one hprodC_b hprodH_m zero_le_one hprodH_b
      hdiff_m hC2 hdiff_b (fun ξ => rfl)]
  calc ‖fourierMultiplier (toLpTop hdiff_m hC2 hdiff_b) g‖
      ≤ ‖fourierMultiplier (toLpTop hdiff_m hC2 hdiff_b)‖ * ‖g‖ :=
        (fourierMultiplier (toLpTop hdiff_m hC2 hdiff_b)).le_opNorm g
    _ ≤ (2 * t ^ 2 / n) * ‖g‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg g)
        exact (opNorm_fourierMultiplier_le _).trans (norm_toLpTop_le hdiff_m hC2 hdiff_b)


end FunctionSpace

section Vedenin
open BoundedContinuousFunction

/-! ## Part II. The Vedenin–Remizov constant `1/15` (`article27`, Hypothesis 1) -/

/-- Lagrange form of Taylor's theorem with all coefficients as iterated derivatives. -/
theorem taylor_lagrange {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) {x y : ℝ} (hxy : x ≠ y) :
    ∃ ξ ∈ Set.uIoo x y, f y = ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x / k.factorial * (y - x) ^ k
      + iteratedDeriv (n + 1) f ξ * (y - x) ^ (n + 1) / (n + 1).factorial := by
  obtain ⟨ξ, hξ, hEq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hxy hf.contDiffOn
  refine ⟨ξ, hξ, ?_⟩
  have hu : UniqueDiffOn ℝ (Set.uIcc x y) := uniqueDiffOn_uIcc hxy
  have hmem : x ∈ Set.uIcc x y := Set.left_mem_uIcc
  rw [taylor_within_apply] at hEq
  have hsum : ∑ k ∈ Finset.range (n + 1),
      (((k.factorial : ℝ))⁻¹ * (y - x) ^ k) • iteratedDerivWithin k f (Set.uIcc x y) x
      = ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x / k.factorial * (y - x) ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n + 1 := by have := Finset.mem_range.mp hk; omega
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt.of_le (by exact_mod_cast hk')) hmem,
      smul_eq_mul]
    ring
  rw [hsum] at hEq
  linarith

theorem iteratedDeriv_cos_zero_even (m : ℕ) : iteratedDeriv (2 * m) Real.cos 0 = (-1) ^ m := by
  rw [Real.iteratedDeriv_even_cos]; simp

theorem iteratedDeriv_cos_zero_odd (m : ℕ) : iteratedDeriv (2 * m + 1) Real.cos 0 = 0 := by
  rw [Real.iteratedDeriv_odd_cos]; simp

/-- Sixth-order Taylor control of `cos` on all of `ℝ`. -/
theorem cos_taylor_six (y : ℝ) :
    |Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24)| ≤ y ^ 6 / 720 := by
  rcases eq_or_ne y 0 with h | h
  · subst h; norm_num
  · obtain ⟨ξ, _, hEq⟩ := taylor_lagrange (n := 5) (Real.contDiff_cos) (Ne.symm h)
    have d1 : iteratedDeriv 1 Real.cos 0 = 0 := iteratedDeriv_cos_zero_odd 0
    have d2 : iteratedDeriv 2 Real.cos 0 = -1 := by
      rw [show (2 : ℕ) = 2 * 1 from rfl, iteratedDeriv_cos_zero_even]; norm_num
    have d3 : iteratedDeriv 3 Real.cos 0 = 0 := iteratedDeriv_cos_zero_odd 1
    have d4 : iteratedDeriv 4 Real.cos 0 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, iteratedDeriv_cos_zero_even]; norm_num
    have d5 : iteratedDeriv 5 Real.cos 0 = 0 := iteratedDeriv_cos_zero_odd 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hEq
    rw [iteratedDeriv_zero, Real.cos_zero, d1, d2, d3, d4, d5] at hEq
    norm_num [Nat.factorial] at hEq
    have hr : |-Real.cos ξ| ≤ 1 := by rw [abs_neg]; exact Real.abs_cos_le_one ξ
    have key : Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24) = -Real.cos ξ * y ^ 6 / 720 := by
      linear_combination hEq
    rw [key, abs_div, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ y ^ 6 by positivity),
      show |(720 : ℝ)| = 720 by norm_num]
    calc |-Real.cos ξ| * y ^ 6 / 720 ≤ 1 * y ^ 6 / 720 := by gcongr
      _ = y ^ 6 / 720 := by ring

/-- Eighth-order Taylor control of `cos` on all of `ℝ`. -/
theorem cos_taylor_eight (y : ℝ) :
    |Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)| ≤ y ^ 8 / 40320 := by
  rcases eq_or_ne y 0 with h | h
  · subst h; norm_num
  · obtain ⟨ξ, _, hEq⟩ := taylor_lagrange (n := 7) (Real.contDiff_cos) (Ne.symm h)
    have d1 : iteratedDeriv 1 Real.cos 0 = 0 := iteratedDeriv_cos_zero_odd 0
    have d2 : iteratedDeriv 2 Real.cos 0 = -1 := by
      rw [show (2 : ℕ) = 2 * 1 from rfl, iteratedDeriv_cos_zero_even]; norm_num
    have d3 : iteratedDeriv 3 Real.cos 0 = 0 := iteratedDeriv_cos_zero_odd 1
    have d4 : iteratedDeriv 4 Real.cos 0 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, iteratedDeriv_cos_zero_even]; norm_num
    have d5 : iteratedDeriv 5 Real.cos 0 = 0 := iteratedDeriv_cos_zero_odd 2
    have d6 : iteratedDeriv 6 Real.cos 0 = -1 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, iteratedDeriv_cos_zero_even]; norm_num
    have d7 : iteratedDeriv 7 Real.cos 0 = 0 := iteratedDeriv_cos_zero_odd 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hEq
    rw [iteratedDeriv_zero, Real.cos_zero, d1, d2, d3, d4, d5, d6, d7] at hEq
    norm_num [Nat.factorial] at hEq
    have hr := Real.abs_cos_le_one ξ
    have key : Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)
        = Real.cos ξ * y ^ 8 / 40320 := by
      linear_combination hEq
    rw [key, abs_div, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ y ^ 8 by positivity),
      show |(40320 : ℝ)| = 40320 by norm_num]
    calc |Real.cos ξ| * y ^ 8 / 40320 ≤ 1 * y ^ 8 / 40320 := by gcongr
      _ = y ^ 8 / 40320 := by ring

/-- Fourier symbol of Vedenin's Chernoff function `⅔ f + ⅙ f(x ± a√(6t))` at `u = a²k²t`. -/
noncomputable def vedeninSymbol (u : ℝ) : ℝ := 2 / 3 + (1 / 3) * Real.cos (Real.sqrt (6 * u))

/-- Fourier symbol of Remizov's Chernoff function `½ f + ¼ f(x ± 2a√t)` at `u = a²k²t`. -/
noncomputable def remizovSymbol (u : ℝ) : ℝ := 1 / 2 + (1 / 2) * Real.cos (2 * Real.sqrt u)

/-- Vedenin's operator `(S(t) f)(x) = ⅔ f(x) + ⅙ f(x + a√(6t)) + ⅙ f(x − a√(6t))`. -/
noncomputable def vedeninOp (a t : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2 / 3 : ℂ) * f x + (1 / 6 : ℂ) * f (x + a * Real.sqrt (6 * t))
    + (1 / 6 : ℂ) * f (x - a * Real.sqrt (6 * t))

/-- On the Fourier mode `e^{ikx}`, Vedenin's operator acts by `vedeninSymbol (a²k²t)`. -/
theorem vedeninOp_fourier_mode (a k t x : ℝ) (ht : 0 ≤ t) :
    vedeninOp a t (fun y => Complex.exp (Complex.I * k * y)) x
      = (vedeninSymbol (a ^ 2 * k ^ 2 * t) : ℂ) * Complex.exp (Complex.I * k * x) := by
  set h : ℝ := a * Real.sqrt (6 * t) with hh
  have hcos : Real.cos (k * h) = Real.cos (Real.sqrt (6 * (a ^ 2 * k ^ 2 * t))) := by
    have hs : Real.sqrt (6 * (a ^ 2 * k ^ 2 * t)) = |k * h| := by
      rw [hh, show 6 * (a ^ 2 * k ^ 2 * t) = (k * a) ^ 2 * (6 * t) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
        show k * (a * Real.sqrt (6 * t)) = (k * a) * Real.sqrt (6 * t) by ring,
        abs_mul (k * a), abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hs, Real.cos_abs]
  have hsum : Complex.exp (Complex.I * k * ((x + h : ℝ) : ℂ)) + Complex.exp (Complex.I * k * ((x - h : ℝ) : ℂ))
      = 2 * (Real.cos (k * h) : ℂ) * Complex.exp (Complex.I * k * x) := by
    rw [Complex.ofReal_cos, Complex.cos, show ((x + h : ℝ) : ℂ) = (x : ℂ) + (h : ℂ) by push_cast; ring,
      show ((x - h : ℝ) : ℂ) = (x : ℂ) - (h : ℂ) by push_cast; ring]
    rw [show Complex.I * k * ((x : ℂ) + h) = Complex.I * k * x + ((k * h : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show Complex.I * k * ((x : ℂ) - h) = Complex.I * k * x + -((k * h : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_add]
    push_cast
    ring_nf
  unfold vedeninOp vedeninSymbol
  rw [← hcos]
  have : (2 / 3 : ℂ) * Complex.exp (Complex.I * k * x)
      + (1 / 6 : ℂ) * Complex.exp (Complex.I * k * ((x + h : ℝ) : ℂ))
      + (1 / 6 : ℂ) * Complex.exp (Complex.I * k * ((x - h : ℝ) : ℂ))
      = (2 / 3 : ℂ) * Complex.exp (Complex.I * k * x)
        + (1 / 6 : ℂ) * (Complex.exp (Complex.I * k * ((x + h : ℝ) : ℂ))
          + Complex.exp (Complex.I * k * ((x - h : ℝ) : ℂ))) := by ring
  simp only [← hh]
  push_cast at this ⊢
  rw [this]
  push_cast at hsum
  rw [hsum]
  push_cast
  ring

/-- **The Vedenin–Remizov constant `1/15`** (`article27`, Hypothesis 1). For `0 ≤ u ≤ 1`,
`|vedeninSymbol u − e^{−u} − u³/15| ≤ u⁴/15`: Vedenin's Chernoff function matches the heat
semigroup through order `u²` and its first defect is exactly `+u³/15`, i.e.
`S(t) − e^{t a²∂²} = −(1/15) a⁶ t³ ∂⁶ + O(t⁴)`. -/
theorem vedenin_remizov_minus_one_fifteenth (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |vedeninSymbol u - Real.exp (-u) - u ^ 3 / 15| ≤ u ^ 4 / 15 := by
  set y := Real.sqrt (6 * u) with hy
  have hy2 : y ^ 2 = 6 * u := Real.sq_sqrt (by positivity)
  have hc := cos_taylor_eight y
  rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, show y ^ 6 = (y ^ 2) ^ 3 by ring,
    show y ^ 8 = (y ^ 2) ^ 4 by ring, hy2] at hc
  have he := Real.exp_bound (x := -u) (by rw [abs_neg, abs_of_nonneg hu0]; exact hu1) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg,
    abs_of_nonneg hu0] at he
  norm_num at he
  unfold vedeninSymbol
  rw [← hy]
  rw [abs_le] at hc he ⊢
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨he1, he2⟩ := he
  have hu4 : 0 ≤ u ^ 4 := by positivity
  constructor <;> nlinarith

/-- **Saturation**: `(vedeninSymbol u − e^{−u}) / u³ → 1/15` as `u → 0⁺`. -/
theorem vedenin_symbol_saturation :
    Tendsto (fun u => (vedeninSymbol u - Real.exp (-u)) / u ^ 3) (𝓝[>] 0) (𝓝 (1 / 15)) := by
  have hlin : Tendsto (fun u : ℝ => u / 15) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun u : ℝ => u / 15) (𝓝 0) (𝓝 (0 / 15)) := (continuous_id.div_const 15).tendsto 0
    rw [zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hlin
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
  have h := vedenin_remizov_minus_one_fifteenth u hu.1.le hu.2.le
  have hu3 : 0 < u ^ 3 := by have := hu.1; positivity
  rw [Real.norm_eq_abs, show (vedeninSymbol u - Real.exp (-u)) / u ^ 3 - 1 / 15
      = (vedeninSymbol u - Real.exp (-u) - u ^ 3 / 15) / u ^ 3 by
        rw [sub_div (vedeninSymbol u - Real.exp (-u)), show u ^ 3 / 15 / u ^ 3 = 1 / 15 by field_simp [hu.1.ne']],
    abs_div, abs_of_pos hu3, div_le_iff₀ hu3]
  calc |vedeninSymbol u - Real.exp (-u) - u ^ 3 / 15| ≤ u ^ 4 / 15 := h
    _ = u / 15 * u ^ 3 := by ring

/-- **Remizov's second-order defect** `−u²/6`: `|remizovSymbol u − e^{−u} + u²/6| ≤ (4/15) u³`
for `0 ≤ u ≤ 1`, so Remizov's function is only first order (`O(1/n)`). -/
theorem remizov_symbol_defect (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |remizovSymbol u - Real.exp (-u) + u ^ 2 / 6| ≤ 4 / 15 * u ^ 3 := by
  set y := 2 * Real.sqrt u with hy
  have hy2 : y ^ 2 = 4 * u := by rw [hy, mul_pow, Real.sq_sqrt hu0]; ring
  have hc := cos_taylor_six y
  rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, show y ^ 6 = (y ^ 2) ^ 3 by ring, hy2] at hc
  have he := Real.exp_bound (x := -u) (by rw [abs_neg, abs_of_nonneg hu0]; exact hu1) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg,
    abs_of_nonneg hu0] at he
  norm_num at he
  unfold remizovSymbol
  rw [← hy]
  rw [abs_le] at hc he ⊢
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨he1, he2⟩ := he
  have hu3 : 0 ≤ u ^ 3 := by positivity
  constructor <;> nlinarith

/-- Remizov's symbol saturates at second order: `(remizovSymbol u − e^{−u}) / u² → −1/6`. -/
theorem remizov_symbol_saturation :
    Tendsto (fun u => (remizovSymbol u - Real.exp (-u)) / u ^ 2) (𝓝[>] 0) (𝓝 (-1 / 6)) := by
  have hlin : Tendsto (fun u : ℝ => 4 / 15 * u) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun u : ℝ => 4 / 15 * u) (𝓝 0) (𝓝 (4 / 15 * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hlin
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
  have h := remizov_symbol_defect u hu.1.le hu.2.le
  have hu2 : 0 < u ^ 2 := by have := hu.1; positivity
  rw [Real.norm_eq_abs, show (remizovSymbol u - Real.exp (-u)) / u ^ 2 - -1 / 6
      = (remizovSymbol u - Real.exp (-u) + u ^ 2 / 6) / u ^ 2 by
        rw [add_div (remizovSymbol u - Real.exp (-u)), show u ^ 2 / 6 / u ^ 2 = 1 / 6 by field_simp [hu.1.ne']]; ring,
    abs_div, abs_of_pos hu2, div_le_iff₀ hu2]
  calc |remizovSymbol u - Real.exp (-u) + u ^ 2 / 6| ≤ 4 / 15 * u ^ 3 := h
    _ = 4 / 15 * u * u ^ 2 := by ring

end Vedenin

section Positivity
open Finset

/-! ## Part III. Positivity barriers

### Moment barriers of positive shift distributions -/

/-- The fourth moment of a nonnegative weight distribution is nonnegative. -/
theorem fourth_moment_nonneg {Q : ℕ} (w s : Fin Q → ℝ) (hw : ∀ q, 0 ≤ w q) :
    0 ≤ ∑ q, w q * s q ^ 4 :=
  Finset.sum_nonneg fun q _ => mul_nonneg (hw q) (by positivity)

/-- Weighted Cauchy–Schwarz for moments: `M₂² ≤ M₄` for a probability weight. -/
theorem moment_cauchy_schwarz {Q : ℕ} (w s : Fin Q → ℝ) (hw : ∀ q, 0 ≤ w q)
    (hsum : ∑ q, w q = 1) :
    (∑ q, w q * s q ^ 2) ^ 2 ≤ ∑ q, w q * s q ^ 4 := by
  set M := ∑ p, w p * s p ^ 2 with hM
  have hnn : 0 ≤ ∑ q, w q * (s q ^ 2 - M) ^ 2 :=
    Finset.sum_nonneg fun q _ => mul_nonneg (hw q) (sq_nonneg _)
  have hexp : ∑ q, w q * (s q ^ 2 - M) ^ 2
      = ∑ q, w q * s q ^ 4 - 2 * M * M + M ^ 2 * ∑ q, w q := by
    rw [show (∑ q, w q * (s q ^ 2 - M) ^ 2)
        = ∑ q, (w q * s q ^ 4 - 2 * M * (w q * s q ^ 2) + M ^ 2 * w q) from
        Finset.sum_congr rfl fun q _ => by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hM]
  rw [hexp, hsum] at hnn
  nlinarith

/-- Fourth-cumulant barrier: for a positive shift distribution with heat-matching second
moment `M₂ = 2τ`, the fourth cumulant satisfies `κ₄ = M₄ − 3M₂² ≥ −2(2τ)²`. -/
theorem cumulant_four_barrier {Q : ℕ} (w s : Fin Q → ℝ) (hw : ∀ q, 0 ≤ w q)
    (hsum : ∑ q, w q = 1) {τ : ℝ} (hM2 : ∑ q, w q * s q ^ 2 = 2 * τ) :
    -2 * (2 * τ) ^ 2 ≤ ∑ q, w q * s q ^ 4 - 3 * (∑ q, w q * s q ^ 2) ^ 2 := by
  have h := moment_cauchy_schwarz w s hw hsum
  rw [hM2] at h ⊢
  linarith

/-- **Biharmonic positive-shift no-go.** For `τ > 0` and a probability weight `w ≥ 0`:
(1) the fourth moment `∑ w_q s_q⁴` can never equal the coefficient `−24τ` required to match
`e^{−τξ⁴} = 1 − τξ⁴ + ⋯` against `∑ w_q cos(s_q ξ) = 1 − M₂ξ²/2 + M₄ξ⁴/24 − ⋯`;
(2) if the second moment vanishes (as it must, `e^{−τξ⁴}` has no `ξ²` term), the symbol is
identically `1` and differs from `e^{−τξ⁴}` at every `ξ ≠ 0`. -/
theorem biharmonic_positive_shift_no_go {Q : ℕ} (w s : Fin Q → ℝ) (hw : ∀ q, 0 ≤ w q)
    (hsum : ∑ q, w q = 1) {τ : ℝ} (hτ : 0 < τ) :
    (∑ q, w q * s q ^ 4 ≠ -24 * τ) ∧
    ((∑ q, w q * s q ^ 2 = 0) → ∀ ξ : ℝ, ξ ≠ 0 →
        ∑ q, w q * Real.cos (s q * ξ) ≠ Real.exp (-τ * ξ ^ 4)) := by
  refine ⟨fun h => ?_, fun h2 ξ hξ => ?_⟩
  · have := fourth_moment_nonneg w s hw
    linarith
  · have hz : ∀ q, w q * s q ^ 2 = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun q _ => mul_nonneg (hw q) (sq_nonneg (s q)))).mp h2
      exact fun q => this q (Finset.mem_univ q)
    have hm : ∑ q, w q * Real.cos (s q * ξ) = 1 := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rcases mul_eq_zero.mp (hz q) with h | h
      · rw [h, zero_mul]
      · have hs : s q = 0 := (pow_eq_zero_iff two_ne_zero).mp h
        rw [hs, zero_mul, Real.cos_zero, mul_one]
    rw [hm]
    have hξ4 : 0 < ξ ^ 4 := (by norm_num : Even 4).pow_pos hξ
    have hlt : Real.exp (-τ * ξ ^ 4) < 1 := by
      calc Real.exp (-τ * ξ ^ 4) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
        _ = 1 := Real.exp_zero
    exact ne_of_gt hlt

/-! ### Sheng–Suzuki order barrier (quadrature form) -/

/-- Partial sums `cᵢ = a₀ + ⋯ + aᵢ` (position of the `i`-th `B`-step in `A`-time). -/
def cPart (a : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ range (i + 1), a j

/-- Partial sums `Yᵢ = b₀ + ⋯ + b_{i-1}` (`B`-time elapsed before the `i`-th `A`-step). -/
def yPart (b : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ range i, b j

/-- Abel summation for the staircase partial sums. -/
theorem abel_telescope (a Z : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range m, (cPart a i * (Z (i + 1) - Z i) + a i * Z i)
      = (∑ j ∈ range m, a j) * Z m := by
  have h : ∀ i, cPart a i * (Z (i + 1) - Z i) + a i * Z i
      = (∑ j ∈ range (i + 1), a j) * Z (i + 1) - (∑ j ∈ range i, a j) * Z i := by
    intro i
    simp only [cPart, Finset.sum_range_succ]
    ring
  rw [Finset.sum_congr rfl (fun i _ => h i)]
  exact (Finset.sum_range_sub (fun k => (∑ j ∈ range k, a j) * Z k) m).trans (by simp)

/-- **Sheng–Suzuki positivity barrier.** Consider the splitting
`e^{a₀hA} e^{b₀hB} e^{a₁hA} e^{b₁hB} ⋯ e^{a_{m-1}hA} e^{b_{m-1}hB}` with consistency
`∑ aᵢ = ∑ bᵢ = 1`. Its third-order conditions in quadrature form read
`∑ bᵢ cᵢ = 1/2`, `∑ bᵢ cᵢ² = 1/3` (the `[A,[A,B]]` condition) and `∑ aᵢ (1 − Yᵢ)² = 1/3`
(the `[B,[A,B]]` condition). If all `B`-steps are forward, `bᵢ ≥ 0`, these are incompatible:
order `≥ 3` forces a negative coefficient.

Proof: by Abel summation the conditions give `∑ aᵢYᵢ = 1/2`, `∑ aᵢYᵢ² = 1/3` and
`∑ cᵢ(Yᵢ₊₁² − Yᵢ²) = 2/3`, hence `∑ᵢ ∫_{Yᵢ}^{Yᵢ₊₁} (cᵢ − y)² dy = 1/3 − 2/3 + 1/3 = 0`. Each integral
(written in closed form `((Yᵢ₊₁ − cᵢ)³ − (Yᵢ − cᵢ)³)/3`) is `≥ 0` and vanishes only if `bᵢ = 0`,
contradicting `∑ bᵢ = 1`. No sign condition on the `aᵢ` is needed. -/
theorem sheng_suzuki_positivity_barrier (m : ℕ) (a b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (ha1 : ∑ i ∈ range m, a i = 1) (hb1 : ∑ i ∈ range m, b i = 1)
    (h1 : ∑ i ∈ range m, b i * cPart a i = 1 / 2)
    (h2 : ∑ i ∈ range m, b i * cPart a i ^ 2 = 1 / 3)
    (h3 : ∑ i ∈ range m, a i * (1 - yPart b i) ^ 2 = 1 / 3) : False := by
  set c := cPart a with hcdef
  set Y := yPart b with hYdef
  have hY : ∀ i, Y (i + 1) - Y i = b i := by
    intro i; simp [hYdef, yPart, Finset.sum_range_succ]
  have hYm : Y m = 1 := hb1
  have hY0 : Y 0 = 0 := by simp [hYdef, yPart]
  have hi := abel_telescope a Y m
  have hii := abel_telescope a (fun k => Y k ^ 2) m
  rw [Finset.sum_add_distrib, ha1, hYm] at hi hii
  have hcb : ∑ i ∈ range m, c i * (Y (i + 1) - Y i) = 1 / 2 := by
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by rw [hY i, mul_comm]
  have haY : ∑ i ∈ range m, a i * Y i = 1 / 2 := by linarith
  have h3' : ∑ i ∈ range m, a i * (1 - Y i) ^ 2
      = ∑ i ∈ range m, a i - 2 * ∑ i ∈ range m, a i * Y i + ∑ i ∈ range m, a i * Y i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have haY2 : ∑ i ∈ range m, a i * Y i ^ 2 = 1 / 3 := by
    rw [h3', ha1, haY] at h3; linarith
  have hcY2 : ∑ i ∈ range m, c i * (Y (i + 1) ^ 2 - Y i ^ 2) = 2 / 3 := by
    linarith
  -- the closed-form integrals `Tᵢ = ∫_{Yᵢ}^{Yᵢ₊₁} (cᵢ − y)² dy`
  set T : ℕ → ℝ := fun i => ((Y (i + 1) - c i) ^ 3 - (Y i - c i) ^ 3) / 3 with hTdef
  have hTeq : ∀ i, T i = b i * c i ^ 2 - c i * (Y (i + 1) ^ 2 - Y i ^ 2)
      + (Y (i + 1) ^ 3 - Y i ^ 3) / 3 := by
    intro i; simp only [hTdef]; rw [← hY i]; ring
  have hcube : ∑ i ∈ range m, (Y (i + 1) ^ 3 - Y i ^ 3) / 3 = 1 / 3 := by
    have hs := Finset.sum_range_sub (fun k => Y k ^ 3) m
    rw [← Finset.sum_div, hs, hYm, hY0]; norm_num
  have hTsum : ∑ i ∈ range m, T i = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => hTeq i), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, h2, hcY2, hcube]
    norm_num
  have hkey : ∀ i, T i = b i * ((Y (i + 1) - c i) ^ 2 + (Y (i + 1) - c i) * (Y i - c i)
      + (Y i - c i) ^ 2) / 3 := by
    intro i; simp only [hTdef]; rw [← hY i]; ring
  have hquad : ∀ x y : ℝ, 0 ≤ x ^ 2 + x * y + y ^ 2 := fun x y => by
    nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  have hTnn : ∀ i ∈ range m, 0 ≤ T i := fun i _ => by
    rw [hkey i]; exact div_nonneg (mul_nonneg (hb i) (hquad _ _)) (by norm_num)
  have hT0 := (Finset.sum_eq_zero_iff_of_nonneg hTnn).mp hTsum
  have hb0 : ∀ i ∈ range m, b i = 0 := by
    intro i hi
    have hz := hT0 i hi
    rw [hkey i] at hz
    have hz' : b i * ((Y (i + 1) - c i) ^ 2 + (Y (i + 1) - c i) * (Y i - c i)
        + (Y i - c i) ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hz' with h | h
    · exact h
    · set x := Y (i + 1) - c i
      set y := Y i - c i
      have hx2 : x ^ 2 = 0 := by nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
      have hy2 : y ^ 2 = 0 := by nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
      have hx : x = 0 := (pow_eq_zero_iff two_ne_zero).mp hx2
      have hy : y = 0 := (pow_eq_zero_iff two_ne_zero).mp hy2
      have : b i = x - y := by rw [← hY i]; simp only [x, y]; ring
      rw [this, hx, hy, sub_zero]
  have : ∑ i ∈ range m, b i = 0 := Finset.sum_eq_zero hb0
  linarith



end Positivity

section NoGoAndSubordination
open MeasureTheory FracLap

/-! ## Part IV. Finite-shift no-go for the fractional Laplacian and Bochner subordination

### Fourier symbols of finite shift schemes -/

/-- Fourier symbol `m(ξ) = ∑_q w_q cos(2π ξ s_q)` of the symmetric shift scheme
`f ↦ ∑_q w_q (f(· + s_q) + f(· − s_q))/2`. -/
noncomputable def shiftSymbol {Q : ℕ} (w s : Fin Q → ℝ) (ξ : ℝ) : ℝ :=
  ∑ q, w q * Real.cos (2 * Real.pi * ξ * s q)

/-- `|1 − cos u| ≤ u²/2` for every real `u`. -/
theorem abs_one_sub_cos_le (u : ℝ) : |1 - Real.cos u| ≤ u ^ 2 / 2 := by
  rw [abs_of_nonneg (by linarith [Real.cos_le_one u])]
  linarith [Real.one_sub_sq_div_two_le_cos (x := u)]

/-- **Symbol bound of a finite shift scheme.** If `∑ w = 1`, then
`|1 − m(ξ)| ≤ 2π² ξ² ∑ |w_q| s_q²`. -/
theorem abs_one_sub_shiftSymbol_le {Q : ℕ} (w s : Fin Q → ℝ) (hw : ∑ q, w q = 1) (ξ : ℝ) :
    |1 - shiftSymbol w s ξ| ≤ 2 * Real.pi ^ 2 * ξ ^ 2 * ∑ q, |w q| * s q ^ 2 := by
  have hsplit : 1 - shiftSymbol w s ξ = ∑ q, w q * (1 - Real.cos (2 * Real.pi * ξ * s q)) := by
    simp only [shiftSymbol, mul_sub, mul_one, Finset.sum_sub_distrib, hw]
  rw [hsplit, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun q _ => ?_)
  rw [abs_mul]
  calc |w q| * |1 - Real.cos (2 * Real.pi * ξ * s q)|
      ≤ |w q| * ((2 * Real.pi * ξ * s q) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (abs_one_sub_cos_le _) (abs_nonneg _)
    _ = 2 * Real.pi ^ 2 * ξ ^ 2 * (|w q| * s q ^ 2) := by ring

/-- **Generator bound under a controlled second moment.** If `∑ w = 1` and
`∑ |w_q| s_q² ≤ C τ` with `τ > 0`, then `|(1 − m_τ(ξ))/τ| ≤ 2π² C ξ²`. -/
theorem shift_symbol_generator_bound {Q : ℕ} (w s : Fin Q → ℝ) (hw : ∑ q, w q = 1)
    {C τ : ℝ} (hτ : 0 < τ) (hmom : ∑ q, |w q| * s q ^ 2 ≤ C * τ) (ξ : ℝ) :
    |(1 - shiftSymbol w s ξ) / τ| ≤ 2 * Real.pi ^ 2 * C * ξ ^ 2 := by
  rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
  calc |1 - shiftSymbol w s ξ| ≤ 2 * Real.pi ^ 2 * ξ ^ 2 * ∑ q, |w q| * s q ^ 2 :=
        abs_one_sub_shiftSymbol_le w s hw ξ
    _ ≤ 2 * Real.pi ^ 2 * ξ ^ 2 * (C * τ) :=
        mul_le_mul_of_nonneg_left hmom (by positivity)
    _ = 2 * Real.pi ^ 2 * C * ξ ^ 2 * τ := by ring

/-- **Finite-shift no-go theorem for the fractional Laplacian.** Let `w τ, s τ : Fin Q → ℝ` be
a finite shift scheme for every `τ > 0` with `∑ w τ = 1` and controlled second moment
`∑ |w τ q| (s τ q)² ≤ C τ`. Then for every `α ∈ (0, 2)` and every `δ > 0` it is impossible that
`(1 − m_τ(ξ))/τ → |2πξ|^α` as `τ → 0⁺` for all `ξ` with `0 < |ξ| < δ`: the symbol of
`-(-Δ)^{α/2}` cannot be reproduced, even pointwise near `ξ = 0`, by finitely many shifts. -/
theorem fractional_laplacian_finite_shift_no_go {Q : ℕ} (w s : ℝ → Fin Q → ℝ) (C : ℝ)
    (hw : ∀ τ : ℝ, 0 < τ → ∑ q, w τ q = 1)
    (hmom : ∀ τ : ℝ, 0 < τ → ∑ q, |w τ q| * s τ q ^ 2 ≤ C * τ)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∀ ξ : ℝ, ξ ≠ 0 → |ξ| < δ →
      Tendsto (fun τ : ℝ => (1 - shiftSymbol (w τ) (s τ) ξ) / τ) (𝓝[>] 0)
        (𝓝 (|2 * Real.pi * ξ| ^ α)) := by
  intro hlim
  have hC : 0 ≤ C := by
    have h := hmom 1 one_pos
    have h0 : 0 ≤ ∑ q, |w 1 q| * s 1 q ^ 2 :=
      Finset.sum_nonneg fun q _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    linarith
  -- the limit inherits the uniform bound
  have hbound : ∀ ξ : ℝ, ξ ≠ 0 → |ξ| < δ →
      |2 * Real.pi * ξ| ^ α ≤ 2 * Real.pi ^ 2 * C * ξ ^ 2 := by
    intro ξ hξ hξδ
    have hl := (hlim ξ hξ hξδ).abs
    have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        |(1 - shiftSymbol (w τ) (s τ) ξ) / τ| ≤ 2 * Real.pi ^ 2 * C * ξ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact shift_symbol_generator_bound (w τ) (s τ) (hw τ hτ) hτ (hmom τ hτ) ξ
    have := le_of_tendsto hl hev
    rwa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at this
  -- choose a small frequency violating the bound
  set β : ℝ := 2 - α with hβ
  have hβ0 : 0 < β := by rw [hβ]; linarith
  set K : ℝ := C / 2 + 1 with hK
  have hK0 : 0 < K := by rw [hK]; linarith
  set r₀ : ℝ := (1 / (2 * K)) ^ β⁻¹ with hr₀
  have hr₀pos : 0 < r₀ := Real.rpow_pos_of_pos (by positivity) _
  set r : ℝ := min r₀ (Real.pi * δ) with hr
  have hrpos : 0 < r := lt_min hr₀pos (by positivity)
  have hrβ : r ^ β ≤ 1 / (2 * K) := by
    calc r ^ β ≤ r₀ ^ β := Real.rpow_le_rpow hrpos.le (min_le_left _ _) hβ0.le
      _ = 1 / (2 * K) := Real.rpow_inv_rpow (by positivity) hβ0.ne'
  set ξ : ℝ := r / (2 * Real.pi) with hξdef
  have hpi : 0 < Real.pi := Real.pi_pos
  have hξpos : 0 < ξ := by positivity
  have hξδ : |ξ| < δ := by
    rw [abs_of_pos hξpos, hξdef, div_lt_iff₀ (by positivity)]
    calc r ≤ Real.pi * δ := min_le_right _ _
      _ < δ * (2 * Real.pi) := by nlinarith
  have h2πξ : |2 * Real.pi * ξ| = r := by
    rw [hξdef, abs_of_pos (by positivity)]; field_simp
  have hb := hbound ξ hξpos.ne' hξδ
  rw [h2πξ] at hb
  have hrhs : 2 * Real.pi ^ 2 * C * ξ ^ 2 = C / 2 * r ^ 2 := by
    rw [hξdef]; field_simp
  rw [hrhs] at hb
  -- `r^α ≤ (C/2) r^2 = (C/2) r^α r^β` forces `1 ≤ (C/2) r^β ≤ 1/2`
  have hsplit : r ^ (2 : ℝ) = r ^ α * r ^ β := by
    rw [← Real.rpow_add hrpos, hβ]; ring_nf
  have hr2 : r ^ (2 : ℕ) = r ^ α * r ^ β := by
    rw [← hsplit]; norm_cast
  rw [hr2] at hb
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hrpos _
  have h1 : 1 ≤ C / 2 * r ^ β := by
    have : r ^ α * 1 ≤ r ^ α * (C / 2 * r ^ β) := by nlinarith
    exact le_of_mul_le_mul_left this hrα
  have h2 : C / 2 * r ^ β ≤ K * (1 / (2 * K)) := by
    have hrβ0 : 0 ≤ r ^ β := Real.rpow_nonneg hrpos.le _
    calc C / 2 * r ^ β ≤ K * r ^ β := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hrβ0
      _ ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left hrβ hK0.le
  have h3 : K * (1 / (2 * K)) = 1 / 2 := by field_simp
  linarith

/-! ### Bochner subordination of a strongly continuous contraction semigroup -/

section Bochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The orbit `t ↦ S t x` is integrable for every finite measure on `ℝ≥0`. -/
theorem integrable_orbit (S : StronglyContinuousContractionSemigroup E) (μ : Measure ℝ≥0)
    [IsFiniteMeasure μ] (x : E) : Integrable (fun t => S t x) μ :=
  (integrable_const ‖x‖).mono' (S.continuous x).aestronglyMeasurable
    (ae_of_all _ fun t => S.norm_apply_le t x)

/-- **Bochner-subordinated operator** `B_μ x = ∫ S t x ∂μ(t)` for a finite Borel measure `μ`
on `ℝ≥0`, as a bounded operator with `‖B_μ‖ ≤ μ(ℝ≥0)`. -/
noncomputable def bochnerSubordinateOp (S : StronglyContinuousContractionSemigroup E)
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ t, S t x ∂μ
      map_add' := fun x y => by
        simp only [map_add]
        exact integral_add (integrable_orbit S μ x) (integrable_orbit S μ y)
      map_smul' := fun c x => by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul c _ }
    (μ.real Set.univ)
    (fun x => by
      change ‖∫ t, S t x ∂μ‖ ≤ μ.real Set.univ * ‖x‖
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const (ae_of_all _ fun t => S.norm_apply_le t x))

theorem bochnerSubordinateOp_apply (S : StronglyContinuousContractionSemigroup E)
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (x : E) :
    bochnerSubordinateOp S μ x = ∫ t, S t x ∂μ := rfl

/-- `‖B_μ‖ ≤ μ(ℝ≥0)`. -/
theorem norm_bochnerSubordinateOp_le (S : StronglyContinuousContractionSemigroup E)
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    ‖bochnerSubordinateOp S μ‖ ≤ μ.real Set.univ :=
  LinearMap.mkContinuous_norm_le _ measureReal_nonneg _

/-- **Contractivity:** for a probability measure, `‖B_μ‖ ≤ 1`. -/
theorem norm_bochnerSubordinateOp_le_one (S : StronglyContinuousContractionSemigroup E)
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] : ‖bochnerSubordinateOp S μ‖ ≤ 1 := by
  simpa using norm_bochnerSubordinateOp_le S μ

/-- **Commutation with the semigroup:** `B_μ (S r x) = S r (B_μ x)`. -/
theorem bochnerSubordinateOp_comm (S : StronglyContinuousContractionSemigroup E)
    (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (r : ℝ≥0) (x : E) :
    bochnerSubordinateOp S μ (S r x) = S r (bochnerSubordinateOp S μ x) := by
  simp only [bochnerSubordinateOp_apply]
  rw [← ContinuousLinearMap.integral_comp_comm (S r) (integrable_orbit S μ x)]
  exact integral_congr_ae (ae_of_all _ fun t => S.commute_apply t r x)

/-- **Non-vacuous instance:** the Dirac measure at `t` subordinates to `S t` itself. -/
theorem bochnerSubordinateOp_dirac (S : StronglyContinuousContractionSemigroup E) (t : ℝ≥0) :
    bochnerSubordinateOp S (Measure.dirac t) = S t := by
  ext x
  rw [bochnerSubordinateOp_apply, integral_dirac]

/-- Additive convolution `μ ⋆ ν = (μ × ν).map (+)` of measures on `ℝ≥0`. -/
noncomputable def addConv (μ ν : Measure ℝ≥0) : Measure ℝ≥0 :=
  (μ.prod ν).map (fun p : ℝ≥0 × ℝ≥0 => p.1 + p.2)

instance (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsFiniteMeasure (addConv μ ν) := by
  unfold addConv; infer_instance

/-- **Convolution semigroup law of Bochner subordination:**
`B_{μ ⋆ ν} = B_μ ∘ B_ν` (Fubini + `S(a + b) = S a S b`). -/
theorem bochnerSubordinateOp_addConv (S : StronglyContinuousContractionSemigroup E)
    (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    bochnerSubordinateOp S (addConv μ ν)
      = (bochnerSubordinateOp S μ).comp (bochnerSubordinateOp S ν) := by
  ext x
  rw [ContinuousLinearMap.comp_apply, bochnerSubordinateOp_apply, bochnerSubordinateOp_apply,
    addConv, integral_map (by fun_prop) (S.continuous x).aestronglyMeasurable]
  have hint : Integrable (fun p : ℝ≥0 × ℝ≥0 => S (p.1 + p.2) x) (μ.prod ν) :=
    (integrable_const ‖x‖).mono'
      ((S.continuous x).comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
      (ae_of_all _ fun p => S.norm_apply_le _ x)
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [bochnerSubordinateOp_apply, S.add_apply]
  exact ContinuousLinearMap.integral_comp_comm (S a) (integrable_orbit S ν x)

end Bochner

end NoGoAndSubordination

section NewParts
open BoundedContinuousFunction

/-! ## Part V. The space `UC_b(ℝ)`, strong continuity of translations, and the four-term
variable-coefficient shift scheme -/

section UCb

open BoundedContinuousFunction

/-- `UC_b(ℝ)`: the bounded uniformly continuous functions, a linear subspace of `ℝ →ᵇ ℝ`. -/
def UCb : Submodule ℝ (ℝ →ᵇ ℝ) where
  carrier := {f | UniformContinuous (f : ℝ → ℝ)}
  add_mem' {f g} hf hg := by
    simp only [Set.mem_setOf_eq, BoundedContinuousFunction.coe_add] at hf hg ⊢
    exact hf.add hg
  zero_mem' := by
    simp only [Set.mem_setOf_eq, BoundedContinuousFunction.coe_zero]
    exact uniformContinuous_const
  smul_mem' c f hf := by
    simp only [Set.mem_setOf_eq, BoundedContinuousFunction.coe_smul] at hf ⊢
    exact hf.const_smul c

theorem mem_UCb {f : ℝ →ᵇ ℝ} : f ∈ UCb ↔ UniformContinuous (f : ℝ → ℝ) := Iff.rfl

/-- `UC_b(ℝ)` is closed in `ℝ →ᵇ ℝ` (uniform limits of uniformly continuous functions are
uniformly continuous); hence it is a Banach space. -/
theorem isClosed_UCb : IsClosed (UCb : Set (ℝ →ᵇ ℝ)) := by
  refine isClosed_of_closure_subset fun f hf => ?_
  rw [SetLike.mem_coe, mem_UCb, Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 3) (by positivity)
  rw [SetLike.mem_coe, mem_UCb, Metric.uniformContinuous_iff] at hg
  obtain ⟨δ, hδ, hgδ⟩ := hg (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun {x y} hxy => ?_⟩
  have h1 : dist (f x) (g x) < ε / 3 := lt_of_le_of_lt (dist_coe_le_dist x) hfg
  have h2 : dist (g y) (f y) < ε / 3 := by
    rw [dist_comm]; exact lt_of_le_of_lt (dist_coe_le_dist y) hfg
  have h3 := hgδ hxy
  calc dist (f x) (f y) ≤ dist (f x) (g x) + dist (g x) (g y) + dist (g y) (f y) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by gcongr
    _ = ε := by ring

instance : CompleteSpace UCb := isClosed_UCb.completeSpace_coe

/-- Translations preserve `UC_b(ℝ)`. -/
theorem shiftOp_mem_UCb (h : ℝ) {f : ℝ →ᵇ ℝ} (hf : f ∈ UCb) : shiftOp h f ∈ UCb := by
  rw [mem_UCb] at hf ⊢
  have : (shiftOp h f : ℝ → ℝ) = (f : ℝ → ℝ) ∘ (fun x => x + h) := by
    funext x; simp
  rw [this]
  exact hf.comp (uniformContinuous_id.add uniformContinuous_const)

/-- `‖T_h f − f‖ ≤ ε` as soon as `|f(x + h) − f(x)| ≤ ε` for all `x`. -/
theorem norm_shiftOp_sub_le {f : ℝ →ᵇ ℝ} {h ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ x, |f (x + h) - f x| ≤ ε) : ‖shiftOp h f - f‖ ≤ ε := by
  refine (BoundedContinuousFunction.norm_le hε).2 fun x => ?_
  simpa [Real.norm_eq_abs] using hb x

/-- **Strong continuity of translations on `UC_b(ℝ)`, and its failure off `UC_b(ℝ)`.** For
`f ∈ ℝ →ᵇ ℝ`, `T_h f → f` in sup norm as `h → 0` if and only if `f` is uniformly continuous. -/
theorem tendsto_shiftOp_iff (f : ℝ →ᵇ ℝ) :
    Tendsto (fun h => shiftOp h f) (𝓝 0) (𝓝 f) ↔ f ∈ UCb := by
  constructor
  · intro hT
    rw [mem_UCb, Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp hT ε hε
    refine ⟨δ, hδ, fun {x y} hxy => ?_⟩
    have hh : dist (x - y) 0 < δ := by rw [dist_zero_right, Real.norm_eq_abs, ← Real.dist_eq]; exact hxy
    have hd := hball hh
    have hp : dist ((shiftOp (x - y) f) y) (f y) ≤ dist (shiftOp (x - y) f) f := dist_coe_le_dist y
    rw [shiftOp_apply, show y + (x - y) = x by ring] at hp
    exact lt_of_le_of_lt hp hd
  · intro hf
    rw [mem_UCb, Metric.uniformContinuous_iff] at hf
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hfδ⟩ := hf (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun {h} hh => ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs] at hh
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (norm_shiftOp_sub_le (ε := ε / 2) (by positivity) fun x => ?_)
      (by linarith)
    have hx : dist (x + h) x < δ := by rw [Real.dist_eq]; simpa using hh
    have := (hfδ hx).le
    rwa [Real.dist_eq] at this

/-- Strong continuity of the translation group on `UC_b(ℝ)`: `‖T_h f − f‖ → 0`. -/
theorem shiftOp_strongly_continuous_UCb {f : ℝ →ᵇ ℝ} (hf : f ∈ UCb) :
    Tendsto (fun h => ‖shiftOp h f - f‖) (𝓝 0) (𝓝 0) := by
  have := (tendsto_shiftOp_iff f).2 hf
  simpa using (tendsto_iff_norm_sub_tendsto_zero.mp this)

/-- The bounded continuous function `x ↦ sin(x²)`. -/
noncomputable def sinSq : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => Real.sin (x ^ 2), by fun_prop⟩ 2
    (fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 := Real.abs_sin_le_one (x ^ 2)
      have h2 := Real.abs_sin_le_one (y ^ 2)
      calc |Real.sin (x ^ 2) - Real.sin (y ^ 2)| ≤ |Real.sin (x ^ 2)| + |Real.sin (y ^ 2)| :=
            abs_sub _ _
        _ ≤ 2 := by linarith)

@[simp] theorem sinSq_apply (x : ℝ) : sinSq x = Real.sin (x ^ 2) := rfl

/-- `sin(x²)` is bounded and continuous but not uniformly continuous. -/
theorem sinSq_not_mem_UCb : sinSq ∉ UCb := by
  rw [mem_UCb, Metric.uniformContinuous_iff]
  push Not
  refine ⟨1, one_pos, fun δ hδ => ?_⟩
  set N : ℕ := ⌈(Real.pi / δ) ^ 2⌉₊ + 1 with hN
  set y : ℝ := Real.sqrt (2 * Real.pi * N) with hy
  set x : ℝ := Real.sqrt (2 * Real.pi * N + Real.pi / 2) with hx
  have hpi := Real.pi_pos
  have hNpos : (0 : ℝ) < N := by positivity
  have hy2 : y ^ 2 = 2 * Real.pi * N := Real.sq_sqrt (by positivity)
  have hx2 : x ^ 2 = 2 * Real.pi * N + Real.pi / 2 := Real.sq_sqrt (by positivity)
  have hy0 : 0 < y := Real.sqrt_pos.mpr (by positivity)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hyx : y ≤ x := Real.sqrt_le_sqrt (by linarith)
  have hNge : (Real.pi / δ) ^ 2 ≤ N := by
    have := Nat.le_ceil ((Real.pi / δ) ^ 2)
    rw [hN]; push_cast; linarith
  have hylarge : Real.pi / δ ≤ y := by
    rw [hy]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  refine ⟨x, y, ?_, ?_⟩
  · rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    have hsum : 0 < x + y := by linarith
    have hdiff : x - y = (Real.pi / 2) / (x + y) := by
      field_simp
      nlinarith [hx2, hy2]
    rw [hdiff, div_lt_iff₀ hsum]
    have : Real.pi ≤ δ * y := by
      rw [div_le_iff₀ hδ] at hylarge; linarith
    nlinarith
  · simp only [sinSq_apply, Real.dist_eq]
    rw [hx2, hy2]
    have h1 : Real.sin (2 * Real.pi * N + Real.pi / 2) = 1 := by
      rw [show 2 * Real.pi * (N : ℝ) + Real.pi / 2 = Real.pi / 2 + (N : ℕ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have h2 : Real.sin (2 * Real.pi * N) = 0 := by
      rw [show 2 * Real.pi * (N : ℝ) = (2 * N : ℕ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
    rw [h1, h2]; norm_num

/-- **Translations are not strongly continuous on `C_b(ℝ)`:** for `f(x) = sin(x²)`,
`T_h f` does not converge to `f` in sup norm. -/
theorem shiftOp_not_strongly_continuous_Cb :
    ¬ Tendsto (fun h => shiftOp h sinSq) (𝓝 0) (𝓝 sinSq) := by
  rw [tendsto_shiftOp_iff]
  exact sinSq_not_mem_UCb

/-- The group law of translations: `T_{h+k} = T_h ∘ T_k`. -/
theorem shiftOp_add (h k : ℝ) : shiftOp (h + k) = shiftOp h * shiftOp k := by
  ext f x
  simp only [shiftOp_apply, ContinuousLinearMap.mul_apply]
  congr 1; ring

theorem shiftOp_zero : shiftOp 0 = 1 := by
  ext f x; simp

/-- The Banach space `UC_b(ℝ)` of bounded uniformly continuous functions, as a type. -/
abbrev UniformlyContinuousBounded : Type := UCb

/-- The translation group restricted to `UC_b(ℝ)`. -/
noncomputable def ucbShift (h : ℝ) : UCb →L[ℝ] UCb :=
  ContinuousLinearMap.codRestrict ((shiftOp h).comp UCb.subtypeL) UCb
    (fun f => shiftOp_mem_UCb h f.2)

@[simp] theorem coe_ucbShift (h : ℝ) (f : UCb) :
    ((ucbShift h f : UCb) : ℝ →ᵇ ℝ) = shiftOp h (f : ℝ →ᵇ ℝ) := rfl

/-- Translations act isometrically on `UC_b(ℝ)`. -/
theorem norm_ucbShift_apply (h : ℝ) (f : UCb) : ‖ucbShift h f‖ = ‖f‖ :=
  norm_shiftOp_apply h (f : ℝ →ᵇ ℝ)

theorem ucbShift_add (h k : ℝ) : ucbShift (h + k) = ucbShift h * ucbShift k := by
  ext f : 2
  simp [shiftOp_add]

theorem ucbShift_zero : ucbShift 0 = 1 := by
  ext f : 2
  simp [shiftOp_zero]

/-- **Strong continuity of the translation group on `UC_b(ℝ)`.** -/
theorem tendsto_ucbShift (f : UCb) : Tendsto (fun h => ucbShift h f) (𝓝 0) (𝓝 f) :=
  tendsto_subtype_rng.2 ((tendsto_shiftOp_iff (f : ℝ →ᵇ ℝ)).2 f.2)

/-! ### The four-term variable-coefficient shift scheme

For `a, b, c ∈ ℝ →ᵇ ℝ` and `t ≥ 0`,
`(S(t) f)(x) = ¼ f(x + 2a(x)√t) + ¼ f(x − 2a(x)√t) + ½ f(x + 2b(x)t) + t c(x) f(x)`,
a Chernoff function for `L f = a² f'' + b f' + c f`. -/

/-- The continuous map `x ↦ x + g(x)·s`. -/
def varShiftCM (g : ℝ →ᵇ ℝ) (s : ℝ) : C(ℝ, ℝ) := ⟨fun x => x + g x * s, by fun_prop⟩

@[simp] theorem varShiftCM_apply (g : ℝ →ᵇ ℝ) (s x : ℝ) : varShiftCM g s x = x + g x * s := rfl

/-- The variable shift `f ↦ f(· + g(·)·s)` as a contraction on `ℝ →ᵇ ℝ`. -/
noncomputable def varShift (g : ℝ →ᵇ ℝ) (s : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => f.compContinuous (varShiftCM g s)
      map_add' := fun f h => by ext x; simp [BoundedContinuousFunction.compContinuous_apply]
      map_smul' := fun c f => by ext x; simp [BoundedContinuousFunction.compContinuous_apply] }
    1 (fun f => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 (fun x => ?_)
      show ‖(f.compContinuous (varShiftCM g s)) x‖ ≤ ‖f‖
      rw [BoundedContinuousFunction.compContinuous_apply]
      exact f.norm_coe_le_norm _)

@[simp] theorem varShift_apply (g : ℝ →ᵇ ℝ) (s : ℝ) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    varShift g s f x = f (x + g x * s) := rfl

/-- Multiplication by a bounded continuous function. -/
noncomputable def mulBy (c : ℝ →ᵇ ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => c * f
      map_add' := fun f h => mul_add c f h
      map_smul' := fun r f => by
        ext x
        simp only [BoundedContinuousFunction.coe_mul, BoundedContinuousFunction.coe_smul,
          Pi.mul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    ‖c‖ (fun f => norm_mul_le c f)

@[simp] theorem mulBy_apply (c f : ℝ →ᵇ ℝ) (x : ℝ) : mulBy c f x = c x * f x := rfl

/-- **Remizov's four-term variable-coefficient shift Chernoff function** on `ℝ →ᵇ ℝ`. -/
noncomputable def remizovFourTerm (a b c : ℝ →ᵇ ℝ) (t : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  (1 / 4 : ℝ) • varShift a (2 * Real.sqrt t) + (1 / 4 : ℝ) • varShift a (-(2 * Real.sqrt t))
    + (1 / 2 : ℝ) • varShift b (2 * t) + t • mulBy c

theorem remizovFourTerm_apply (a b c : ℝ →ᵇ ℝ) (t : ℝ) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    remizovFourTerm a b c t f x
      = 1 / 4 * f (x + 2 * a x * Real.sqrt t) + 1 / 4 * f (x - 2 * a x * Real.sqrt t)
        + 1 / 2 * f (x + 2 * b x * t) + t * (c x * f x) := by
  simp only [remizovFourTerm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul, Pi.add_apply,
    Pi.smul_apply, varShift_apply, mulBy_apply, smul_eq_mul]
  ring_nf

/-- **Stability:** `‖S(t)‖ ≤ 1 + ‖c‖ t ≤ e^{‖c‖ t}` for `t ≥ 0`. -/
theorem norm_remizovFourTerm_le (a b c : ℝ →ᵇ ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖remizovFourTerm a b c t‖ ≤ 1 + ‖c‖ * t := by
  have hv : ∀ g s, ‖varShift g s‖ ≤ 1 := fun g s => LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hm : ‖mulBy c‖ ≤ ‖c‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg c) _
  have q4 : (0 : ℝ) < 1 / 4 := by norm_num
  have q2 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : ‖(1 / 4 : ℝ) • varShift a (2 * Real.sqrt t)‖ ≤ 1 / 4 := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos q4]; nlinarith [hv a (2 * Real.sqrt t)]
  have h2 : ‖(1 / 4 : ℝ) • varShift a (-(2 * Real.sqrt t))‖ ≤ 1 / 4 := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos q4]; nlinarith [hv a (-(2 * Real.sqrt t))]
  have h3 : ‖(1 / 2 : ℝ) • varShift b (2 * t)‖ ≤ 1 / 2 := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos q2]; nlinarith [hv b (2 * t)]
  have h4 : ‖t • mulBy c‖ ≤ ‖c‖ * t := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg ht]; nlinarith [norm_nonneg (mulBy c)]
  unfold remizovFourTerm
  set A := (1 / 4 : ℝ) • varShift a (2 * Real.sqrt t)
  set B := (1 / 4 : ℝ) • varShift a (-(2 * Real.sqrt t))
  set C := (1 / 2 : ℝ) • varShift b (2 * t)
  set D := t • mulBy c
  have n1 := norm_add_le (A + B + C) D
  have n2 := norm_add_le (A + B) C
  have n3 := norm_add_le A B
  linarith

theorem norm_remizovFourTerm_le_exp (a b c : ℝ →ᵇ ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖remizovFourTerm a b c t‖ ≤ Real.exp (‖c‖ * t) := by
  refine le_trans (norm_remizovFourTerm_le a b c ht) ?_
  have := Real.add_one_le_exp (‖c‖ * t)
  linarith

/-- The product of two bounded uniformly continuous functions is uniformly continuous. -/
theorem mul_mem_UCb {c f : ℝ →ᵇ ℝ} (hc : c ∈ UCb) (hf : f ∈ UCb) : mulBy c f ∈ UCb := by
  rw [mem_UCb, Metric.uniformContinuous_iff] at hc hf ⊢
  intro ε hε
  set K := ‖c‖ + ‖f‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := hc (ε / (2 * K)) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hf (ε / (2 * K)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {x y} hxy => ?_⟩
  have hc1 := h₁ (lt_of_lt_of_le hxy (min_le_left _ _))
  have hf1 := h₂ (lt_of_lt_of_le hxy (min_le_right _ _))
  rw [Real.dist_eq] at hc1 hf1 ⊢
  simp only [mulBy_apply]
  have hcx : |c x| ≤ ‖c‖ := by simpa [Real.norm_eq_abs] using c.norm_coe_le_norm x
  have hfy : |f y| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y
  have hA : |c x| * |f x - f y| ≤ ‖c‖ * (ε / (2 * K)) :=
    mul_le_mul hcx hf1.le (abs_nonneg _) (norm_nonneg _)
  have hB : |c x - c y| * |f y| ≤ (ε / (2 * K)) * ‖f‖ :=
    mul_le_mul hc1.le hfy (abs_nonneg _) (by positivity)
  have hC : ‖c‖ * (ε / (2 * K)) + (ε / (2 * K)) * ‖f‖ < ε := by
    rw [show ‖c‖ * (ε / (2 * K)) + (ε / (2 * K)) * ‖f‖ = ε * ((‖c‖ + ‖f‖) / (2 * K)) by ring]
    have : (‖c‖ + ‖f‖) / (2 * K) < 1 := by
      rw [div_lt_one (by positivity), hK]; linarith [norm_nonneg c, norm_nonneg f]
    nlinarith
  have hE : |c x * f x - c y * f y| = |c x * (f x - f y) + (c x - c y) * f y| := by
    congr 1; ring
  have hT : |c x * (f x - f y) + (c x - c y) * f y|
      ≤ |c x| * |f x - f y| + |c x - c y| * |f y| := by
    rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
  linarith

/-- **The four-term scheme preserves `UC_b(ℝ)`** when `a, b, c ∈ UC_b(ℝ)`. -/
theorem remizovFourTerm_mem_UCb {a b c : ℝ →ᵇ ℝ} (ha : a ∈ UCb) (hb : b ∈ UCb) (hc : c ∈ UCb)
    (t : ℝ) {f : ℝ →ᵇ ℝ} (hf : f ∈ UCb) : remizovFourTerm a b c t f ∈ UCb := by
  have hvar : ∀ g : ℝ →ᵇ ℝ, g ∈ UCb → ∀ s, varShift g s f ∈ UCb := by
    intro g hg s
    rw [mem_UCb] at hg hf ⊢
    have : (varShift g s f : ℝ → ℝ) = (f : ℝ → ℝ) ∘ (fun x => x + g x * s) := by
      funext x; simp
    rw [this]
    have hgs : UniformContinuous (fun x => (g : ℝ → ℝ) x * s) := by
      have : (fun x => (g : ℝ → ℝ) x * s) = fun x => s • (g : ℝ → ℝ) x := by
        funext x; rw [smul_eq_mul, mul_comm]
      rw [this]; exact hg.const_smul s
    exact hf.comp (uniformContinuous_id.add hgs)
  unfold remizovFourTerm
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  exact UCb.add_mem (UCb.add_mem (UCb.add_mem (UCb.smul_mem _ (hvar a ha _))
    (UCb.smul_mem _ (hvar a ha _))) (UCb.smul_mem _ (hvar b hb _)))
    (UCb.smul_mem _ (mul_mem_UCb hc hf))

/-! ### Uniform Chernoff tangency of the four-term scheme -/

/-- Taylor's formula of order `n` with a uniform bound `M` on `|f^{(n+1)}|`. -/
theorem taylor_remainder_le {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) {M : ℝ}
    (hM : ∀ x, |iteratedDeriv (n + 1) f x| ≤ M) (x h : ℝ) :
    |f (x + h) - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x / k.factorial * h ^ k|
      ≤ M * |h| ^ (n + 1) / (n + 1).factorial := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp only [add_zero]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [zero_pow hk]
    · simp
  · obtain ⟨ξ, _, hEq⟩ := taylor_lagrange hf (show x ≠ x + h by intro h0; apply hh; linarith)
    rw [show x + h - x = h by ring] at hEq
    rw [hEq, add_sub_cancel_left, abs_div, abs_mul, abs_pow,
      abs_of_pos (show (0 : ℝ) < (n + 1).factorial by positivity)]
    gcongr
    exact hM ξ

/-- **Uniform-in-`x` Chernoff tangency of order `t^{3/2}`.** For `f` of class `C³` with
`|f''| ≤ M₂`, `|f'''| ≤ M₃` and `0 ≤ t`,
`|S(t)f(x) − f(x) − t (a(x)² f''(x) + b(x) f'(x) + c(x) f(x))| ≤ (2/3) M₃ ‖a‖³ t√t + M₂ ‖b‖² t²`
for every `x ∈ ℝ`. -/
theorem remizovFourTerm_tangency (a b c f : ℝ →ᵇ ℝ) (hf : ContDiff ℝ 3 (f : ℝ → ℝ))
    {M₂ M₃ : ℝ} (hM₂ : ∀ x, |iteratedDeriv 2 f x| ≤ M₂) (hM₃ : ∀ x, |iteratedDeriv 3 f x| ≤ M₃)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |remizovFourTerm a b c t f x - f x
        - t * (a x ^ 2 * iteratedDeriv 2 f x + b x * iteratedDeriv 1 f x + c x * f x)|
      ≤ 2 / 3 * M₃ * ‖a‖ ^ 3 * (t * Real.sqrt t) + M₂ * ‖b‖ ^ 2 * t ^ 2 := by
  set s := Real.sqrt t with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg t
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht
  have hax : |a x| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using a.norm_coe_le_norm x
  have hbx : |b x| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using b.norm_coe_le_norm x
  have hR1 := taylor_remainder_le (n := 2) hf hM₃ x (2 * a x * s)
  have hR2 := taylor_remainder_le (n := 2) hf hM₃ x (-(2 * a x * s))
  have hR3 := taylor_remainder_le (n := 1) (hf.of_le (by norm_num)) hM₂ x (2 * b x * t)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, Nat.factorial,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, mul_one, zero_add, Nat.succ_eq_add_one,
    Nat.reduceAdd, Nat.reduceMul] at hR1 hR2 hR3
  rw [remizovFourTerm_apply, ← hs, show x - 2 * a x * s = x + -(2 * a x * s) by ring]
  set R1 := f (x + 2 * a x * s) - (f x + iteratedDeriv 1 f x * (2 * a x * s)
    + iteratedDeriv 2 f x / 2 * (2 * a x * s) ^ 2) with hR1def
  set R2 := f (x + -(2 * a x * s)) - (f x + iteratedDeriv 1 f x * -(2 * a x * s)
    + iteratedDeriv 2 f x / 2 * (-(2 * a x * s)) ^ 2) with hR2def
  set R3 := f (x + 2 * b x * t) - (f x + iteratedDeriv 1 f x * (2 * b x * t)) with hR3def
  have hkey : 1 / 4 * f (x + 2 * a x * s) + 1 / 4 * f (x + -(2 * a x * s))
      + 1 / 2 * f (x + 2 * b x * t) + t * (c x * f x) - f x
      - t * (a x ^ 2 * iteratedDeriv 2 f x + b x * iteratedDeriv 1 f x + c x * f x)
      = 1 / 4 * R1 + 1 / 4 * R2 + 1 / 2 * R3 := by
    rw [hR1def, hR2def, hR3def, ← hs2]; ring
  rw [hkey]
  have habs : |2 * a x * s| ^ 3 ≤ 8 * ‖a‖ ^ 3 * (t * s) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs0, show |(2 : ℝ)| = 2 by norm_num, mul_pow, mul_pow]
    have : s ^ 3 = t * s := by rw [pow_succ, hs2]
    rw [this]
    have h3 : |a x| ^ 3 ≤ ‖a‖ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hax 3
    have : 0 ≤ t * s := mul_nonneg ht hs0
    nlinarith
  have habs' : |-(2 * a x * s)| ^ 3 ≤ 8 * ‖a‖ ^ 3 * (t * s) := by rw [abs_neg]; exact habs
  have hbabs : |2 * b x * t| ^ 2 ≤ 4 * ‖b‖ ^ 2 * t ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg ht, show |(2 : ℝ)| = 2 by norm_num]
    have h2 : |b x| ^ 2 ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbx 2
    nlinarith [sq_nonneg t]
  have hM₃0 : 0 ≤ M₃ := le_trans (abs_nonneg _) (hM₃ 0)
  have hM₂0 : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM₂ 0)
  have e1 : |R1| ≤ M₃ * (8 * ‖a‖ ^ 3 * (t * s)) / 6 := by
    refine le_trans (show |R1| ≤ M₃ * |2 * a x * s| ^ 3 / 6 by simpa [hR1def] using hR1) ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs hM₃0) (by norm_num)
  have e2 : |R2| ≤ M₃ * (8 * ‖a‖ ^ 3 * (t * s)) / 6 := by
    refine le_trans (show |R2| ≤ M₃ * |-(2 * a x * s)| ^ 3 / 6 by simpa [hR2def] using hR2) ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs' hM₃0) (by norm_num)
  have e3 : |R3| ≤ M₂ * (4 * ‖b‖ ^ 2 * t ^ 2) / 2 := by
    refine le_trans (show |R3| ≤ M₂ * |2 * b x * t| ^ 2 / 2 by simpa [hR3def] using hR3) ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbabs hM₂0) (by norm_num)
  calc |1 / 4 * R1 + 1 / 4 * R2 + 1 / 2 * R3|
      ≤ 1 / 4 * |R1| + 1 / 4 * |R2| + 1 / 2 * |R3| := by
        have := abs_add_three (1 / 4 * R1) (1 / 4 * R2) (1 / 2 * R3)
        simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num),
          abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)] at this
        exact this
    _ ≤ 1 / 4 * (M₃ * (8 * ‖a‖ ^ 3 * (t * s)) / 6) + 1 / 4 * (M₃ * (8 * ‖a‖ ^ 3 * (t * s)) / 6)
        + 1 / 2 * (M₂ * (4 * ‖b‖ ^ 2 * t ^ 2) / 2) := by gcongr
    _ = 2 / 3 * M₃ * ‖a‖ ^ 3 * (t * s) + M₂ * ‖b‖ ^ 2 * t ^ 2 := by ring

/-- **Sup-norm Chernoff tangency.** If moreover `L f = a² f'' + b f' + c f` is given as an
element `g` of `ℝ →ᵇ ℝ`, then `‖S(t)f − f − t g‖_∞ ≤ (2/3) M₃ ‖a‖³ t√t + M₂ ‖b‖² t²`. -/
theorem remizovFourTerm_tangency_norm (a b c f g : ℝ →ᵇ ℝ) (hf : ContDiff ℝ 3 (f : ℝ → ℝ))
    {M₂ M₃ : ℝ} (hM₂ : ∀ x, |iteratedDeriv 2 f x| ≤ M₂) (hM₃ : ∀ x, |iteratedDeriv 3 f x| ≤ M₃)
    (hg : ∀ x, g x = a x ^ 2 * iteratedDeriv 2 f x + b x * iteratedDeriv 1 f x + c x * f x)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖remizovFourTerm a b c t f - f - t • g‖
      ≤ 2 / 3 * M₃ * ‖a‖ ^ 3 * (t * Real.sqrt t) + M₂ * ‖b‖ ^ 2 * t ^ 2 := by
  have hM₃0 : 0 ≤ M₃ := le_trans (abs_nonneg _) (hM₃ 0)
  have hM₂0 : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM₂ 0)
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
  have h := remizovFourTerm_tangency a b c f hf hM₂ hM₃ ht x
  rw [← hg x] at h
  simpa [Real.norm_eq_abs] using h

/-- **Order `t²` tangency for `C⁴` data.** If `|f''| ≤ M₂` and `|f⁗| ≤ M₄`, the odd third-order
terms of the two diffusive shifts cancel and the defect is
`≤ (1/3) M₄ ‖a‖⁴ t² + M₂ ‖b‖² t²`, uniformly in `x`. -/
theorem remizovFourTerm_tangency_four (a b c f : ℝ →ᵇ ℝ) (hf : ContDiff ℝ 4 (f : ℝ → ℝ))
    {M₂ M₄ : ℝ} (hM₂ : ∀ x, |iteratedDeriv 2 f x| ≤ M₂) (hM₄ : ∀ x, |iteratedDeriv 4 f x| ≤ M₄)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |remizovFourTerm a b c t f x - f x
        - t * (a x ^ 2 * iteratedDeriv 2 f x + b x * iteratedDeriv 1 f x + c x * f x)|
      ≤ (1 / 3 * M₄ * ‖a‖ ^ 4 + M₂ * ‖b‖ ^ 2) * t ^ 2 := by
  set s := Real.sqrt t with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg t
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht
  have hax : |a x| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using a.norm_coe_le_norm x
  have hbx : |b x| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using b.norm_coe_le_norm x
  have hR1 := taylor_remainder_le (n := 3) hf hM₄ x (2 * a x * s)
  have hR2 := taylor_remainder_le (n := 3) hf hM₄ x (-(2 * a x * s))
  have hR3 := taylor_remainder_le (n := 1) (hf.of_le (by norm_num)) hM₂ x (2 * b x * t)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, Nat.factorial,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, mul_one, zero_add, Nat.succ_eq_add_one,
    Nat.reduceAdd, Nat.reduceMul] at hR1 hR2 hR3
  rw [remizovFourTerm_apply, ← hs, show x - 2 * a x * s = x + -(2 * a x * s) by ring]
  set R1 := f (x + 2 * a x * s) - (f x + iteratedDeriv 1 f x * (2 * a x * s)
    + iteratedDeriv 2 f x / 2 * (2 * a x * s) ^ 2 + iteratedDeriv 3 f x / 6 * (2 * a x * s) ^ 3)
    with hR1def
  set R2 := f (x + -(2 * a x * s)) - (f x + iteratedDeriv 1 f x * -(2 * a x * s)
    + iteratedDeriv 2 f x / 2 * (-(2 * a x * s)) ^ 2
    + iteratedDeriv 3 f x / 6 * (-(2 * a x * s)) ^ 3) with hR2def
  set R3 := f (x + 2 * b x * t) - (f x + iteratedDeriv 1 f x * (2 * b x * t)) with hR3def
  have hkey : 1 / 4 * f (x + 2 * a x * s) + 1 / 4 * f (x + -(2 * a x * s))
      + 1 / 2 * f (x + 2 * b x * t) + t * (c x * f x) - f x
      - t * (a x ^ 2 * iteratedDeriv 2 f x + b x * iteratedDeriv 1 f x + c x * f x)
      = 1 / 4 * R1 + 1 / 4 * R2 + 1 / 2 * R3 := by
    rw [hR1def, hR2def, hR3def, ← hs2]; ring
  rw [hkey]
  have habs : |2 * a x * s| ^ 4 ≤ 16 * ‖a‖ ^ 4 * t ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs0, show |(2 : ℝ)| = 2 by norm_num, mul_pow, mul_pow]
    have : s ^ 4 = t ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
    rw [this]
    have h4 : |a x| ^ 4 ≤ ‖a‖ ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hax 4
    nlinarith [sq_nonneg t]
  have habs' : |-(2 * a x * s)| ^ 4 ≤ 16 * ‖a‖ ^ 4 * t ^ 2 := by rw [abs_neg]; exact habs
  have hbabs : |2 * b x * t| ^ 2 ≤ 4 * ‖b‖ ^ 2 * t ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg ht, show |(2 : ℝ)| = 2 by norm_num]
    have h2 : |b x| ^ 2 ≤ ‖b‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbx 2
    nlinarith [sq_nonneg t]
  have hM₄0 : 0 ≤ M₄ := le_trans (abs_nonneg _) (hM₄ 0)
  have hM₂0 : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM₂ 0)
  have e1 : |R1| ≤ M₄ * (16 * ‖a‖ ^ 4 * t ^ 2) / 24 := by
    refine le_trans (show |R1| ≤ M₄ * |2 * a x * s| ^ 4 / 24 by simpa [hR1def] using hR1) ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs hM₄0) (by norm_num)
  have e2 : |R2| ≤ M₄ * (16 * ‖a‖ ^ 4 * t ^ 2) / 24 := by
    refine le_trans (show |R2| ≤ M₄ * |-(2 * a x * s)| ^ 4 / 24 by simpa [hR2def] using hR2) ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs' hM₄0) (by norm_num)
  have e3 : |R3| ≤ M₂ * (4 * ‖b‖ ^ 2 * t ^ 2) / 2 := by
    refine le_trans (show |R3| ≤ M₂ * |2 * b x * t| ^ 2 / 2 by simpa [hR3def] using hR3) ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbabs hM₂0) (by norm_num)
  calc |1 / 4 * R1 + 1 / 4 * R2 + 1 / 2 * R3|
      ≤ 1 / 4 * |R1| + 1 / 4 * |R2| + 1 / 2 * |R3| := by
        have := abs_add_three (1 / 4 * R1) (1 / 4 * R2) (1 / 2 * R3)
        simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num),
          abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)] at this
        exact this
    _ ≤ 1 / 4 * (M₄ * (16 * ‖a‖ ^ 4 * t ^ 2) / 24) + 1 / 4 * (M₄ * (16 * ‖a‖ ^ 4 * t ^ 2) / 24)
        + 1 / 2 * (M₂ * (4 * ‖b‖ ^ 2 * t ^ 2) / 2) := by gcongr
    _ = (1 / 3 * M₄ * ‖a‖ ^ 4 + M₂ * ‖b‖ ^ 2) * t ^ 2 := by ring

/-- Sup-norm form of the order-`t²` tangency for `C⁴` data. -/
theorem remizovFourTerm_tangency_four_norm (a b c f g : ℝ →ᵇ ℝ) (hf : ContDiff ℝ 4 (f : ℝ → ℝ))
    {M₂ M₄ : ℝ} (hM₂ : ∀ x, |iteratedDeriv 2 f x| ≤ M₂) (hM₄ : ∀ x, |iteratedDeriv 4 f x| ≤ M₄)
    (hg : ∀ x, g x = a x ^ 2 * iteratedDeriv 2 f x + b x * iteratedDeriv 1 f x + c x * f x)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖remizovFourTerm a b c t f - f - t • g‖ ≤ (1 / 3 * M₄ * ‖a‖ ^ 4 + M₂ * ‖b‖ ^ 2) * t ^ 2 := by
  have hM₄0 : 0 ≤ M₄ := le_trans (abs_nonneg _) (hM₄ 0)
  have hM₂0 : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM₂ 0)
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
  have h := remizovFourTerm_tangency_four a b c f hf hM₂ hM₄ ht x
  rw [← hg x] at h
  simpa [Real.norm_eq_abs] using h

end UCb

/-! ## Part VI. Global rate of Vedenin's scheme and the two-point Hankel barrier -/

/-- `|aⁿ − bⁿ| ≤ n |a − b|` for `|a|, |b| ≤ 1`. -/
theorem abs_pow_sub_pow_le_of_abs_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (n : ℕ) :
    |a ^ n - b ^ n| ≤ n * |a - b| := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
      rw [h]
      have hbn : |b ^ n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hb
      calc |a * (a ^ n - b ^ n) + (a - b) * b ^ n|
          ≤ |a| * |a ^ n - b ^ n| + |a - b| * |b ^ n| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ 1 * (n * |a - b|) + |a - b| * 1 := by
            gcongr
        _ = ((n + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

theorem abs_vedeninSymbol_le_one {u : ℝ} (hu : 0 ≤ u) : |vedeninSymbol u| ≤ 1 := by
  unfold vedeninSymbol
  have h1 := Real.neg_one_le_cos (Real.sqrt (6 * u))
  have h2 := Real.cos_le_one (Real.sqrt (6 * u))
  rw [abs_le]; constructor <;> linarith

/-- **Global rate of Vedenin's scheme on each Fourier mode.** For `0 ≤ u ≤ n`,
`|vedeninSymbol(u/n)ⁿ − e^{−u}| ≤ (2/15) u³/n²`; in operator language, with `u = a²k²t`, the
`n`-step error on the mode `e^{ikx}` is at most `(2/15) a⁶ k⁶ t³ / n²`. -/
theorem vedenin_global_rate (u : ℝ) (n : ℕ) (hn : 1 ≤ n) (hu0 : 0 ≤ u) (hun : u ≤ n) :
    |vedeninSymbol (u / n) ^ n - Real.exp (-u)| ≤ 2 / 15 * u ^ 3 / (n : ℝ) ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set v := u / n with hv
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ 1 := by rw [hv, div_le_one hnR]; exact hun
  have he : Real.exp (-u) = Real.exp (-v) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; rw [hv]; field_simp
  rw [he]
  have hE : |Real.exp (-v)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith
  have hloc := vedenin_remizov_minus_one_fifteenth v hv0 hv1
  have hloc' : |vedeninSymbol v - Real.exp (-v)| ≤ 2 / 15 * v ^ 3 := by
    have hv4 : v ^ 4 ≤ v ^ 3 := by
      have := pow_le_pow_of_le_one hv0 hv1 (show 3 ≤ 4 by norm_num); linarith
    calc |vedeninSymbol v - Real.exp (-v)|
        = |(vedeninSymbol v - Real.exp (-v) - v ^ 3 / 15) + v ^ 3 / 15| := by ring_nf
      _ ≤ |vedeninSymbol v - Real.exp (-v) - v ^ 3 / 15| + |v ^ 3 / 15| := abs_add_le _ _
      _ ≤ v ^ 4 / 15 + v ^ 3 / 15 := by
          rw [abs_of_nonneg (show 0 ≤ v ^ 3 / 15 by positivity)]; linarith
      _ ≤ 2 / 15 * v ^ 3 := by linarith
  calc |vedeninSymbol v ^ n - Real.exp (-v) ^ n|
      ≤ n * |vedeninSymbol v - Real.exp (-v)| :=
        abs_pow_sub_pow_le_of_abs_le_one (abs_vedeninSymbol_le_one hv0) hE n
    _ ≤ n * (2 / 15 * v ^ 3) := by gcongr
    _ = 2 / 15 * u ^ 3 / (n : ℝ) ^ 2 := by rw [hv]; field_simp

/-- **Two-point Hankel barrier.** For nonnegative weights the Hankel matrix of moments
`[[M₀, M₂], [M₂, M₄]]` is positive semidefinite: `M₂² ≤ M₀ M₄`. A positive shift scheme can
therefore not match a target with `M₂² > M₀ M₄`. -/
theorem hankel_two_point_barrier {Q : ℕ} (w s : Fin Q → ℝ) (hw : ∀ q, 0 ≤ w q) :
    (∑ q, w q * s q ^ 2) ^ 2 ≤ (∑ q, w q) * ∑ q, w q * s q ^ 4 := by
  have key := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun q => Real.sqrt (w q)) (fun q => Real.sqrt (w q) * s q ^ 2)
  have e1 : ∑ q, Real.sqrt (w q) * (Real.sqrt (w q) * s q ^ 2) = ∑ q, w q * s q ^ 2 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw q)]
  have e2 : ∑ q, Real.sqrt (w q) ^ 2 = ∑ q, w q :=
    Finset.sum_congr rfl fun q _ => Real.sq_sqrt (hw q)
  have e3 : ∑ q, (Real.sqrt (w q) * s q ^ 2) ^ 2 = ∑ q, w q * s q ^ 4 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw q)]; ring
  rw [e1, e2, e3] at key
  exact key

/-- The `4/15` form of the global Vedenin rate (`u = a²k²t`): the `n`-step error on the Fourier
mode `e^{ikx}` is at most `(4/15) a⁶k⁶t³/n²` (in fact at most half of it). -/
theorem vedenin_global_rate_four_fifteenths (u : ℝ) (n : ℕ) (hn : 1 ≤ n) (hu0 : 0 ≤ u)
    (hun : u ≤ n) : |vedeninSymbol (u / n) ^ n - Real.exp (-u)| ≤ 4 / 15 * u ^ 3 / (n : ℝ) ^ 2 := by
  refine (vedenin_global_rate u n hn hu0 hun).trans ?_
  have : 0 ≤ u ^ 3 / (n : ℝ) ^ 2 := by positivity
  rw [mul_div_assoc, mul_div_assoc]
  linarith

end NewParts

end ChernoffProductNotes.UniformShifts
