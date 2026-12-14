import Mathlib
import ChernoffProductNotes.UniformlyContinuousShiftSchemes

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# Vedenin's Hypothesis 1 on trigonometric polynomials

`article27` (Remizov, "approximation subspaces"), §3: for the heat equation `u_t = a² u_xx` on
`UC_b(ℝ)` the semigroup is given by the Poisson integral
`(e^{tL} u₀)(x) = ∫ Φ(x − y, t) u₀(y) dy`, `Φ(x, t) = (2a√(πt))⁻¹ exp(−x²/(4a²t))`; Remizov's
Chernoff function is `G(t)f = ¼ f(x + 2a√t) + ¼ f(x − 2a√t) + ½ f(x)` and Vedenin's is
`S(t)f = ⅔ f(x) + ⅙ f(x + a√(6t)) + ⅙ f(x − a√(6t))`.
**Hypothesis 1** there: `S` has an approximation subspace of order `1/n²`, and on some vectors
`u₀ ∈ UC_b(ℝ)` it converges faster than `G`.

This module proves the hypothesis on the subspace of trigonometric polynomials:

* `heatSemigroup` is the Poisson integral above (and the identity for `t ≤ 0`);
  `heatSemigroup_fourier_mode`: `e^{tL} e^{ik·} = e^{−a²k²t} e^{ik·}` (Gaussian integral).
* `vedenin_trig_rate`: for `f = ∑_{k ∈ s} c_k e^{ikx}` with `|k| ≤ K`, every `t ∈ [0, T]`, every
  `x` and every `n ≥ max 1 (a²K²T)`,
  `|S(t/n)ⁿ f(x) − (e^{tL} f)(x)| ≤ (2/15) (a²K²T)³ (∑ |c_k|) / n²`.
  So trigonometric polynomials lie in the approximation subspace `A^{[0,T]}_{1/n²}` of `S`
  (sup-norm over `x`, uniformly in `t ∈ [0, T]`).
* `remizov_cos_error_lower`: for `u₀ = cos`, `0 < a²t ≤ 1/4` and `n ≥ 1`,
  `|G(t/n)ⁿ u₀(0) − (e^{tL} u₀)(0)| ≥ (a²t)² / (20 n)`; hence (`remizov_cos_not_order_two`)
  `G` does not converge at rate `O(1/n²)` on `cos`, while `S` does.
* `vedenin_hypothesis1_trig`: the two statements together.

Functions are complex-valued `ℝ → ℂ`; real trigonometric polynomials
`∑ (α_k cos kx + β_k sin kx)` are the case `c_{±k} = (α_k ∓ iβ_k)/2`. The semigroup is used only
through its Poisson-integral formula on these functions; the `C₀`-semigroup property on
`UC_b(ℝ)` is not formalized here.
-/

open Filter Topology Set MeasureTheory

namespace ChernoffProductNotes.UniformShifts

section VedeninHypothesis

/-- Complex trigonometric polynomial `x ↦ ∑_{k ∈ s} c_k e^{ikx}` (finitely many real frequencies). -/
noncomputable def trigPoly (s : Finset ℝ) (c : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ s, c k * Complex.exp (Complex.I * k * x)

/-- The heat semigroup `e^{t a² ∂²}` as the Poisson integral
`∫ (2a√(πt))⁻¹ exp(−(x − y)²/(4a²t)) f(y) dy` for `t > 0`, and the identity for `t ≤ 0`. -/
noncomputable def heatSemigroup (a t : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if t ≤ 0 then f x else
    ∫ y : ℝ, (((2 * a * Real.sqrt (Real.pi * t))⁻¹
      * Real.exp (-(x - y) ^ 2 / (4 * a ^ 2 * t)) : ℝ) : ℂ) * f y

/-- Remizov's Chernoff function `G(t)f = ½ f(x) + ¼ f(x + 2a√t) + ¼ f(x − 2a√t)`. -/
noncomputable def remizovOp (a t : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / 2 : ℂ) * f x + (1 / 4 : ℂ) * f (x + 2 * a * Real.sqrt t)
    + (1 / 4 : ℂ) * f (x - 2 * a * Real.sqrt t)

/-- The Gaussian kernel times a Fourier mode is a complex quadratic exponential. -/
lemma heatKernel_mode (a k t x y : ℝ) (ha : 0 < a) (ht : 0 < t) :
    (((2 * a * Real.sqrt (Real.pi * t))⁻¹ * Real.exp (-(x - y) ^ 2 / (4 * a ^ 2 * t)) : ℝ) : ℂ)
        * Complex.exp (Complex.I * k * y)
      = (((2 * a * Real.sqrt (Real.pi * t))⁻¹ : ℝ) : ℂ)
        * Complex.exp (((-1 / (4 * a ^ 2 * t) : ℝ) : ℂ) * (y : ℂ) ^ 2
          + (((2 * x / (4 * a ^ 2 * t) : ℝ) : ℂ) + Complex.I * k) * y
          + ((-x ^ 2 / (4 * a ^ 2 * t) : ℝ) : ℂ)) := by
  have hs : (4 * a ^ 2 * t : ℝ) ≠ 0 := by positivity
  rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

lemma heat_b_re (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    (((-1 / (4 * a ^ 2 * t) : ℝ) : ℂ)).re < 0 := by
  rw [Complex.ofReal_re]
  have : 0 < 4 * a ^ 2 * t := by positivity
  exact div_neg_of_neg_of_pos (by norm_num) this

lemma integrable_heatKernel_mode (a k t x : ℝ) (ha : 0 < a) (ht : 0 < t) :
    Integrable (fun y : ℝ => (((2 * a * Real.sqrt (Real.pi * t))⁻¹
      * Real.exp (-(x - y) ^ 2 / (4 * a ^ 2 * t)) : ℝ) : ℂ) * Complex.exp (Complex.I * k * y)) := by
  simp_rw [heatKernel_mode a k t x _ ha ht]
  exact (integrable_cexp_quadratic' (heat_b_re a t ha ht) _ _).const_mul _

/-- **Heat semigroup on a Fourier mode**: `e^{tL} e^{ik·} = e^{−a²k²t} e^{ik·}` for `t > 0`. -/
theorem heatSemigroup_fourier_mode (a k t x : ℝ) (ha : 0 < a) (ht : 0 < t) :
    heatSemigroup a t (fun y => Complex.exp (Complex.I * k * y)) x
      = (Real.exp (-(a ^ 2 * k ^ 2 * t)) : ℂ) * Complex.exp (Complex.I * k * x) := by
  have hnt : ¬ t ≤ 0 := not_le.mpr ht
  simp only [heatSemigroup, hnt, ite_false]
  simp_rw [heatKernel_mode a k t x _ ha ht]
  rw [integral_const_mul, integral_cexp_quadratic (heat_b_re a t ha ht)]
  have hs : 0 < 4 * a ^ 2 * t := by positivity
  have hpi : (Real.pi : ℂ) / -((-1 / (4 * a ^ 2 * t) : ℝ) : ℂ) = ((Real.pi * (4 * a ^ 2 * t) : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hsqrt : Real.sqrt (Real.pi * (4 * a ^ 2 * t)) = 2 * a * Real.sqrt (Real.pi * t) := by
    rw [show Real.pi * (4 * a ^ 2 * t) = (2 * a) ^ 2 * (Real.pi * t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hcpow : ((Real.pi * (4 * a ^ 2 * t) : ℝ) : ℂ) ^ (1 / 2 : ℂ)
      = ((2 * a * Real.sqrt (Real.pi * t) : ℝ) : ℂ) := by
    rw [← hsqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    ring_nf
  have hpos : 0 < 2 * a * Real.sqrt (Real.pi * t) := by
    have : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
    positivity
  rw [hpi, hcpow, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one,
    one_mul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `e^{tL}` on a trigonometric polynomial, `t ≥ 0`. -/
theorem heatSemigroup_trigPoly (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) (s : Finset ℝ) (c : ℝ → ℂ) :
    heatSemigroup a t (trigPoly s c)
      = trigPoly s (fun k => (Real.exp (-(a ^ 2 * k ^ 2 * t)) : ℂ) * c k) := by
  funext x
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    simp [heatSemigroup, trigPoly]
  have hnt : ¬ t ≤ 0 := not_le.mpr hpos
  have hmode := fun k => heatSemigroup_fourier_mode a k t x ha hpos
  simp only [heatSemigroup, hnt, ite_false] at hmode ⊢
  simp only [trigPoly, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have e : (fun y : ℝ => (((2 * a * Real.sqrt (Real.pi * t))⁻¹
        * Real.exp (-(x - y) ^ 2 / (4 * a ^ 2 * t)) : ℝ) : ℂ) * (c k * Complex.exp (Complex.I * k * y)))
        = fun y : ℝ => c k * ((((2 * a * Real.sqrt (Real.pi * t))⁻¹
          * Real.exp (-(x - y) ^ 2 / (4 * a ^ 2 * t)) : ℝ) : ℂ) * Complex.exp (Complex.I * k * y)) := by
      funext y; ring
    rw [e, integral_const_mul, hmode k]
    ring
  · intro k _
    refine ((integrable_heatKernel_mode a k t x ha hpos).const_mul (c k)).congr
      (Eventually.of_forall fun y => ?_)
    simp only
    ring

theorem vedeninOp_trigPoly (a τ : ℝ) (hτ : 0 ≤ τ) (s : Finset ℝ) (c : ℝ → ℂ) :
    vedeninOp a τ (trigPoly s c)
      = trigPoly s (fun k => (vedeninSymbol (a ^ 2 * k ^ 2 * τ) : ℂ) * c k) := by
  funext x
  have h := fun k => vedeninOp_fourier_mode a k τ x hτ
  simp only [vedeninOp, trigPoly] at h ⊢
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination (c k) * h k

theorem vedeninOp_iterate_trigPoly (a τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) (s : Finset ℝ) (c : ℝ → ℂ) :
    (vedeninOp a τ)^[n] (trigPoly s c)
      = trigPoly s (fun k => (vedeninSymbol (a ^ 2 * k ^ 2 * τ) : ℂ) ^ n * c k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, vedeninOp_trigPoly a τ hτ]
    congr 1
    funext k
    ring

/-- On the Fourier mode `e^{ikx}`, Remizov's operator acts by `remizovSymbol (a²k²t)`. -/
theorem remizovOp_fourier_mode (a k t x : ℝ) (_ht : 0 ≤ t) :
    remizovOp a t (fun y => Complex.exp (Complex.I * k * y)) x
      = (remizovSymbol (a ^ 2 * k ^ 2 * t) : ℂ) * Complex.exp (Complex.I * k * x) := by
  set h : ℝ := 2 * a * Real.sqrt t with hh
  have hcos : Real.cos (k * h) = Real.cos (2 * Real.sqrt (a ^ 2 * k ^ 2 * t)) := by
    have hs : 2 * Real.sqrt (a ^ 2 * k ^ 2 * t) = |k * h| := by
      rw [hh, show a ^ 2 * k ^ 2 * t = (k * a) ^ 2 * t by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
        show k * (2 * a * Real.sqrt t) = 2 * ((k * a) * Real.sqrt t) by ring,
        abs_mul 2, abs_mul (k * a), abs_of_nonneg (Real.sqrt_nonneg _)]
      norm_num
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
  unfold remizovOp remizovSymbol
  rw [← hcos]
  have e1 : (x + 2 * a * Real.sqrt t : ℝ) = x + h := by rw [hh]
  have e2 : (x - 2 * a * Real.sqrt t : ℝ) = x - h := by rw [hh]
  have := hsum
  push_cast at this ⊢
  rw [show Complex.I * (k : ℂ) * ((x : ℂ) + 2 * (a : ℂ) * (Real.sqrt t : ℂ))
      = Complex.I * k * ((x + h : ℝ) : ℂ) by rw [hh]; push_cast; ring,
    show Complex.I * (k : ℂ) * ((x : ℂ) - 2 * (a : ℂ) * (Real.sqrt t : ℂ))
      = Complex.I * k * ((x - h : ℝ) : ℂ) by rw [hh]; push_cast; ring]
  push_cast
  linear_combination (1 / 4 : ℂ) * this

theorem remizovOp_trigPoly (a τ : ℝ) (hτ : 0 ≤ τ) (s : Finset ℝ) (c : ℝ → ℂ) :
    remizovOp a τ (trigPoly s c)
      = trigPoly s (fun k => (remizovSymbol (a ^ 2 * k ^ 2 * τ) : ℂ) * c k) := by
  funext x
  have h := fun k => remizovOp_fourier_mode a k τ x hτ
  simp only [remizovOp, trigPoly] at h ⊢
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination (c k) * h k

theorem remizovOp_iterate_trigPoly (a τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) (s : Finset ℝ) (c : ℝ → ℂ) :
    (remizovOp a τ)^[n] (trigPoly s c)
      = trigPoly s (fun k => (remizovSymbol (a ^ 2 * k ^ 2 * τ) : ℂ) ^ n * c k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, remizovOp_trigPoly a τ hτ]
    congr 1
    funext k
    ring

lemma norm_exp_I_mul (k x : ℝ) : ‖Complex.exp (Complex.I * k * x)‖ = 1 := by
  rw [show Complex.I * (k : ℂ) * (x : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- **Vedenin's scheme has order `1/n²` on trigonometric polynomials**, uniformly for
`t ∈ [0, T]` and in sup-norm over `x`: for `f = ∑_{k∈s} c_k e^{ikx}` with `|k| ≤ K` and
`n ≥ max 1 (a²K²T)`, `|S(t/n)ⁿ f(x) − (e^{tL} f)(x)| ≤ (2/15)(a²K²T)³ (∑ |c_k|) / n²`. -/
theorem vedenin_trig_rate (a T K : ℝ) (ha : 0 < a) (s : Finset ℝ) (hs : ∀ k ∈ s, |k| ≤ K)
    (c : ℝ → ℂ) (n : ℕ) (hn : 1 ≤ n) (hnK : a ^ 2 * K ^ 2 * T ≤ n) :
    ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      ‖(vedeninOp a (t / n))^[n] (trigPoly s c) x - heatSemigroup a t (trigPoly s c) x‖
        ≤ 2 / 15 * (a ^ 2 * K ^ 2 * T) ^ 3 * (∑ k ∈ s, ‖c k‖) / (n : ℝ) ^ 2 := by
  intro t ht x
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [vedeninOp_iterate_trigPoly a (t / n) (div_nonneg ht.1 hnR.le),
    heatSemigroup_trigPoly a t ha ht.1]
  simp only [trigPoly]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun k hk => ?_
  set u := a ^ 2 * k ^ 2 * t with hu
  have hu0 : 0 ≤ u := by have := ht.1; positivity
  have hk2 : k ^ 2 ≤ K ^ 2 := by
    have := hs k hk
    have hK : 0 ≤ K := (abs_nonneg k).trans this
    rw [← sq_abs k]; exact pow_le_pow_left₀ (abs_nonneg k) this 2
  have huK : u ≤ a ^ 2 * K ^ 2 * T := by
    rw [hu]
    have h1 : a ^ 2 * k ^ 2 ≤ a ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_left hk2 (by positivity)
    calc a ^ 2 * k ^ 2 * t ≤ a ^ 2 * K ^ 2 * t := mul_le_mul_of_nonneg_right h1 ht.1
      _ ≤ a ^ 2 * K ^ 2 * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have hun : u ≤ n := huK.trans hnK
  have hrate := vedenin_global_rate u n hn hu0 hun
  have hsym : a ^ 2 * k ^ 2 * (t / n) = u / n := by rw [hu]; ring
  rw [hsym]
  have e : (vedeninSymbol (u / n) : ℂ) ^ n * c k * Complex.exp (Complex.I * k * x)
      - (Real.exp (-u) : ℂ) * c k * Complex.exp (Complex.I * k * x)
      = c k * (((vedeninSymbol (u / n) ^ n - Real.exp (-u) : ℝ) : ℂ)
        * Complex.exp (Complex.I * k * x)) := by push_cast; ring
  rw [e, norm_mul, norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hu3 : u ^ 3 ≤ (a ^ 2 * K ^ 2 * T) ^ 3 := pow_le_pow_left₀ hu0 huK 3
  calc ‖c k‖ * |vedeninSymbol (u / n) ^ n - Real.exp (-u)|
      ≤ ‖c k‖ * (2 / 15 * u ^ 3 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hrate (norm_nonneg _)
    _ ≤ ‖c k‖ * (2 / 15 * (a ^ 2 * K ^ 2 * T) ^ 3 / (n : ℝ) ^ 2) := by gcongr
    _ = 2 / 15 * (a ^ 2 * K ^ 2 * T) ^ 3 * ‖c k‖ / (n : ℝ) ^ 2 := by ring

/-- Scalar lower bound for Remizov's symbol: for `0 < u ≤ 1/4` and `n ≥ 1`,
`e^{−u} − remizovSymbol(u/n)ⁿ ≥ u²/(20 n)`. -/
theorem remizov_rate_lower (u : ℝ) (n : ℕ) (hn : 1 ≤ n) (hu0 : 0 < u) (hu1 : u ≤ 1 / 4) :
    u ^ 2 / (20 * n) ≤ Real.exp (-u) - remizovSymbol (u / n) ^ n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set v := u / n with hv
  have hv0 : 0 < v := div_pos hu0 hnpos
  have hvu : v ≤ u := by rw [hv]; exact div_le_self hu0.le hnR
  have hv1 : v ≤ 1 / 4 := hvu.trans hu1
  set g := remizovSymbol v with hg
  set E := Real.exp (-v) with hE
  have hd := remizov_symbol_defect v hv0.le (by linarith)
  rw [abs_le] at hd
  have hE1 : 1 - v ≤ E := by have := Real.add_one_le_exp (-v); rw [hE]; linarith
  have hv3 : v ^ 3 ≤ v ^ 2 / 4 := by nlinarith
  have h1 : v ^ 2 / 10 ≤ E - g := by nlinarith [hd.2]
  have h2 : 1 - 2 * v ≤ g := by nlinarith [hd.1]
  have hg0 : 0 ≤ g := by linarith
  have hgE : g ≤ E := by nlinarith
  have hEn : Real.exp (-u) = E ^ n := by
    rw [hE, ← Real.exp_nat_mul]; congr 1; rw [hv]; field_simp
  rw [hEn]
  have hgeom := geom_sum₂_mul E g n
  have hsum : (n : ℝ) * g ^ (n - 1) ≤ ∑ i ∈ Finset.range n, E ^ i * g ^ (n - 1 - i) := by
    have : ∀ i ∈ Finset.range n, g ^ (n - 1) ≤ E ^ i * g ^ (n - 1 - i) := by
      intro i hi
      have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
      calc g ^ (n - 1) = g ^ i * g ^ (n - 1 - i) := by rw [← pow_add]; congr 1; omega
        _ ≤ E ^ i * g ^ (n - 1 - i) := by
          gcongr
    have := Finset.card_nsmul_le_sum (Finset.range n) _ _ this
    simpa [Finset.card_range, nsmul_eq_mul] using this
  have hgpow : 1 / 2 ≤ g ^ (n - 1) := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -2 * v by linarith) (n - 1)
    have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
    rw [hcast] at hb
    have hvn : v * n = u := by rw [hv]; field_simp
    have hpow : (1 + -2 * v) ^ (n - 1) ≤ g ^ (n - 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    nlinarith
  have hsq : v ^ 2 * n = u ^ 2 / n := by rw [hv]; field_simp
  calc u ^ 2 / (20 * n) = v ^ 2 / 10 * (n * (1 / 2)) := by
        rw [show v ^ 2 / 10 * (n * (1 / 2)) = (v ^ 2 * n) / 20 by ring, hsq]; field_simp
    _ ≤ (E - g) * (n * g ^ (n - 1)) := by
        gcongr
    _ ≤ (E - g) * ∑ i ∈ Finset.range n, E ^ i * g ^ (n - 1 - i) := by
        gcongr
    _ = E ^ n - g ^ n := by rw [mul_comm, hgeom]

/-- `cos` as the trigonometric polynomial `½ e^{ix} + ½ e^{−ix}`. -/
theorem cos_eq_trigPoly :
    (fun y : ℝ => (Real.cos y : ℂ)) = trigPoly {1, -1} (fun _ => (1 / 2 : ℂ)) := by
  funext y
  rw [trigPoly, Finset.sum_pair (by norm_num), Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

/-- **Remizov's `G` is only first order on `cos`**: for `0 < a²t ≤ 1/4` and `n ≥ 1`,
`|G(t/n)ⁿ cos (0) − (e^{tL} cos)(0)| ≥ (a²t)²/(20 n)`. -/
theorem remizov_cos_error_lower (a t : ℝ) (ha : 0 < a) (ht : 0 < t) (hat : a ^ 2 * t ≤ 1 / 4)
    (n : ℕ) (hn : 1 ≤ n) :
    (a ^ 2 * t) ^ 2 / (20 * n) ≤
      ‖(remizovOp a (t / n))^[n] (fun y : ℝ => (Real.cos y : ℂ)) 0
        - heatSemigroup a t (fun y : ℝ => (Real.cos y : ℂ)) 0‖ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [cos_eq_trigPoly, remizovOp_iterate_trigPoly a (t / n) (div_nonneg ht.le hnR.le),
    heatSemigroup_trigPoly a t ha ht.le]
  have hlow := remizov_rate_lower (a ^ 2 * t) n hn (by positivity) hat
  have hsym : a ^ 2 * 1 ^ 2 * (t / n) = a ^ 2 * t / n := by ring
  have hsym' : a ^ 2 * (-1) ^ 2 * (t / n) = a ^ 2 * t / n := by ring
  simp only [trigPoly, Finset.sum_pair (show (1 : ℝ) ≠ -1 by norm_num), Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, mul_one]
  rw [hsym, hsym', show a ^ 2 * 1 ^ 2 * t = a ^ 2 * t by ring,
    show a ^ 2 * (-1) ^ 2 * t = a ^ 2 * t by ring]
  have e : (remizovSymbol (a ^ 2 * t / n) : ℂ) ^ n * (1 / 2) + (remizovSymbol (a ^ 2 * t / n) : ℂ) ^ n * (1 / 2)
      - ((Real.exp (-(a ^ 2 * t)) : ℂ) * (1 / 2) + (Real.exp (-(a ^ 2 * t)) : ℂ) * (1 / 2))
      = ((remizovSymbol (a ^ 2 * t / n) ^ n - Real.exp (-(a ^ 2 * t)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact hlow.trans (le_abs_self _)

/-- `G` does not have order `1/n²` on `cos`: for `0 < a²t ≤ 1/4` there is no `C` with
`sup_x |G(t/n)ⁿ cos (x) − (e^{tL} cos)(x)| ≤ C/n²` for all `n ≥ 1`. -/
theorem remizov_cos_not_order_two (a t : ℝ) (ha : 0 < a) (ht : 0 < t) (hat : a ^ 2 * t ≤ 1 / 4) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      ‖(remizovOp a (t / n))^[n] (fun y : ℝ => (Real.cos y : ℂ)) x
        - heatSemigroup a t (fun y : ℝ => (Real.cos y : ℂ)) x‖ ≤ C / (n : ℝ) ^ 2 := by
  rintro ⟨C, hC⟩
  set c := (a ^ 2 * t) ^ 2 / 20 with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (C / c))
  have hn1 : 1 ≤ n := by exact_mod_cast (le_max_left _ _).trans hn.le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlow := remizov_cos_error_lower a t ha ht hat n hn1
  have hup := hC n hn1 0
  have h1 : c / n ≤ C / (n : ℝ) ^ 2 := by
    have : (a ^ 2 * t) ^ 2 / (20 * n) = c / n := by rw [hc]; field_simp
    linarith
  have h2 : c * n ≤ C := by
    rw [div_le_div_iff₀ hnR (by positivity)] at h1
    nlinarith
  have h3 : C / c < n := (le_max_right _ _).trans_lt hn
  rw [div_lt_iff₀ hc0] at h3
  nlinarith

/-- **Vedenin's Hypothesis 1 (`article27`), on trigonometric polynomials.** For the heat equation
`u_t = a² u_xx` (`a > 0`) and `T ≥ 0`:
1. Vedenin's function `S` has order `1/n²` on every trigonometric polynomial
   `f = ∑_{k∈s} c_k e^{ikx}`, uniformly for `t ∈ [0, T]` and in sup-norm over `x`, with the
   explicit bound `(2/15)(a²K²T)³ (∑|c_k|)/n²` for `n ≥ max 1 (a²K²T)`, `K ≥ max |k|`;
2. on `u₀ = cos` Remizov's function `G` does not have order `1/n²` (for every `t` with
   `0 < a²t ≤ 1/4`), while by 1 (with `s = {1, −1}`, `c = ½`) `S` does. -/
theorem vedenin_hypothesis1_trig (a T : ℝ) (ha : 0 < a) :
    (∀ (K : ℝ) (s : Finset ℝ), (∀ k ∈ s, |k| ≤ K) → ∀ (c : ℝ → ℂ) (n : ℕ), 1 ≤ n →
      a ^ 2 * K ^ 2 * T ≤ n → ∀ t ∈ Icc 0 T, ∀ x : ℝ,
        ‖(vedeninOp a (t / n))^[n] (trigPoly s c) x - heatSemigroup a t (trigPoly s c) x‖
          ≤ 2 / 15 * (a ^ 2 * K ^ 2 * T) ^ 3 * (∑ k ∈ s, ‖c k‖) / (n : ℝ) ^ 2) ∧
    (∀ t : ℝ, 0 < t → a ^ 2 * t ≤ 1 / 4 → ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      ‖(remizovOp a (t / n))^[n] (fun y : ℝ => (Real.cos y : ℂ)) x
        - heatSemigroup a t (fun y : ℝ => (Real.cos y : ℂ)) x‖ ≤ C / (n : ℝ) ^ 2) :=
  ⟨fun K s hs c n hn hnK => vedenin_trig_rate a T K ha s hs c n hn hnK,
    fun t ht hat => remizov_cos_not_order_two a t ha ht hat⟩

end VedeninHypothesis

end ChernoffProductNotes.UniformShifts
