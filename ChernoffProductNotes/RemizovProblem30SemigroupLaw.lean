import Mathlib
import ChernoffProductNotes.RemizovProblem30HeatInputs

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false
set_option linter.unusedVariables false

/-!
# The semigroup law for the Dyson-series semigroup of Remizov's Problem 30

`RemizovProblem30HeatInputs` defines `e^{t(∂² + c)} f` as `heatSG t f c x = e^{−t} · (dysonSum …)`,
the Dyson series around the heat semigroup with the shifted potential `c + 1 ≥ 0`. This file
proves, on that definition:

* `hk_conv`: the Chapman–Kolmogorov identity `∫ p_s(x − y) p_t(y − z) dy = p_{s+t}(x − z)` in `ℝ≥0∞`
  (completing the square and the mass-one identity of the heat kernel), and `heat_heat`:
  `P_s P_t g = P_{s+t} g` for measurable `g ≥ 0`.
* `dysonTerm_add`: `A_M(t + s) = ∑_{j ≤ M} A_j^{[A_{M−j}(t)]}(s)` for measurable `V, f ≥ 0`, where
  `A_j^{[g]}` is the `j`-th Dyson term with initial datum `g`.
* `dysonTerm_tsum`, `dysonTerm_const_mul`: countable additivity and homogeneity in the datum.
* `dysonSum_add`: `dysonSum V f (t + s) = dysonSum V (dysonSum V f t) s` (for all measurable
  `V, f ≥ 0`, in `ℝ≥0∞`, with no finiteness assumption).
* `continuous_dysonTerm`, `continuous_heatSG`: for `t > 0` the semigroup is continuous in `x`
  (strong Feller property: only measurability and boundedness of the datum are used).
* `heatSGBounded t f c : ℝ →ᵇ ℝ` (for `t > 0`, `‖c‖ ≤ 1`), with `heatSGBounded_apply`,
  `heatSGBounded_nonneg`, `heatSG_le`.
* `heatSG_add'`: `heatSG (t + s) f c x = heatSG s (heatSG t f c) c x` for measurable `f` bounded
  above, and `heatSG_add` (the same with the bounded continuous function `heatSGBounded t f c`).

`heatSG` reads its datum through `ENNReal.ofReal`, i.e. it only sees `max f 0`; on the cone
`f ≥ 0` (which contains all test data `1/2 ≤ f ≤ 3/2` of the impossibility theorems) this is the
identity. The semigroup law therefore needs no sign assumption on `f`. The finiteness
(`toReal` never meets `⊤`) comes from `dysonSum_ne_top` (`V ≤ 2`, datum bounded above).
-/

namespace RemizovProblem30SemigroupLaw

open MeasureTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal
open RemizovProblem30HeatInputs

/-! ## Chapman–Kolmogorov -/

section ChapmanKolmogorov

/-- Completing the square: `p_s(x − y) p_t(y − z) = p_{s+t}(x − z) p_{st/(s+t)}(m − y)` with
`m = (t x + s z)/(s + t)`. -/
lemma heatKernel_mul_eq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y z : ℝ) :
    heatKernel s (x - y) * heatKernel t (y - z)
      = heatKernel (s + t) (x - z) * heatKernel (s * t / (s + t)) ((t * x + s * z) / (s + t) - y) := by
  have hst : 0 < s + t := by linarith
  have hσ : 0 < s * t / (s + t) := by positivity
  have hsq : Real.sqrt (4 * Real.pi * s) * Real.sqrt (4 * Real.pi * t)
      = Real.sqrt (4 * Real.pi * (s + t)) * Real.sqrt (4 * Real.pi * (s * t / (s + t))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hexp : -(x - y) ^ 2 / (4 * s) + -(y - z) ^ 2 / (4 * t)
      = -(x - z) ^ 2 / (4 * (s + t))
        + -((t * x + s * z) / (s + t) - y) ^ 2 / (4 * (s * t / (s + t))) := by
    field_simp
    ring
  unfold heatKernel
  calc (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-(x - y) ^ 2 / (4 * s)) *
        ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(y - z) ^ 2 / (4 * t)))
      = (Real.sqrt (4 * Real.pi * s) * Real.sqrt (4 * Real.pi * t))⁻¹ *
          Real.exp (-(x - y) ^ 2 / (4 * s) + -(y - z) ^ 2 / (4 * t)) := by
        rw [Real.exp_add, mul_inv]; ring
    _ = _ := by rw [hsq, hexp, Real.exp_add, mul_inv]; ring

/-- **Chapman–Kolmogorov** for the heat kernel, in `ℝ≥0∞`:
`∫ p_s(x − y) p_t(y − z) dy = p_{s+t}(x − z)` for `s, t > 0`. -/
theorem hk_conv {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x z : ℝ) :
    ∫⁻ y, hk s (x - y) * hk t (y - z) = hk (s + t) (x - z) := by
  have hσ : 0 < s * t / (s + t) := by positivity
  have h : ∀ y, hk s (x - y) * hk t (y - z)
      = hk (s + t) (x - z) * hk (s * t / (s + t)) ((t * x + s * z) / (s + t) - y) := by
    intro y
    simp only [hk]
    rw [← ENNReal.ofReal_mul (heatKernel_nonneg _ _), ← ENNReal.ofReal_mul (heatKernel_nonneg _ _),
      heatKernel_mul_eq hs ht]
  simp_rw [h]
  rw [lintegral_const_mul _ (measurable_hk_sub _ _), lintegral_hk hσ, mul_one]

lemma measurable_hk_sub₂ (s : ℝ) : Measurable fun p : ℝ × ℝ => hk s (p.1 - p.2) :=
  ENNReal.measurable_ofReal.comp
    ((continuous_heatKernel s).comp (continuous_fst.sub continuous_snd)).measurable

/-- The heat semigroup law `P_s P_t g = P_{s+t} g` for measurable `g ≥ 0` (Tonelli + `hk_conv`). -/
theorem heat_heat {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (x : ℝ) :
    ∫⁻ z, hk s (x - z) * ∫⁻ y, hk t (z - y) * g y = ∫⁻ y, hk (s + t) (x - y) * g y := by
  have h1 : ∀ z, hk s (x - z) * ∫⁻ y, hk t (z - y) * g y
      = ∫⁻ y, hk s (x - z) * (hk t (z - y) * g y) := fun z =>
    (lintegral_const_mul _ ((measurable_hk_sub t z).mul hg)).symm
  have hmeas : Measurable (Function.uncurry fun z y => hk s (x - z) * (hk t (z - y) * g y)) :=
    ((measurable_hk_sub s x).comp measurable_fst).mul
      ((measurable_hk_sub₂ t).mul (hg.comp measurable_snd))
  simp_rw [h1]
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr fun y => ?_
  have h2 : ∀ z, hk s (x - z) * (hk t (z - y) * g y) = hk s (x - z) * hk t (z - y) * g y :=
    fun z => (mul_assoc _ _ _).symm
  simp_rw [h2]
  have hm2 : Measurable fun z : ℝ => hk t (z - y) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_heatKernel t).comp (continuous_id.sub continuous_const)).measurable
  have hm : Measurable fun z => hk s (x - z) * hk t (z - y) := (measurable_hk_sub s x).mul hm2
  rw [lintegral_mul_const (g y) hm, hk_conv hs ht]

end ChapmanKolmogorov

/-! ## The Dyson terms: linearity in the datum and the semigroup law -/

section DysonLaw

variable {V : ℝ → ℝ≥0∞}

lemma measurable_inner_y (hV : Measurable V) {B : ℝ → ℝ → ℝ≥0∞}
    (hB : Measurable (Function.uncurry B)) (u x r : ℝ) :
    Measurable fun y => hk u (x - y) * (V y * B r y) :=
  (measurable_hk_sub _ _).mul (hV.mul (hB.comp (measurable_const.prodMk measurable_id)))

lemma measurable_duhamel_inner (hV : Measurable V) {B : ℝ → ℝ → ℝ≥0∞}
    (hB : Measurable (Function.uncurry B)) (s x : ℝ) :
    Measurable fun r => ∫⁻ y, hk (s - r) (x - y) * (V y * B r y) :=
  Measurable.lintegral_prod_right'
    (f := fun w : ℝ × ℝ => hk (s - w.1) (x - w.2) * (V w.2 * B w.1 w.2))
    ((measurable_hk_uncurry.comp ((measurable_const.sub measurable_fst).prodMk
      (measurable_const.sub measurable_snd))).mul ((hV.comp measurable_snd).mul hB))

lemma measurable_duhamel_inner₂ (hV : Measurable V) {B : ℝ → ℝ → ℝ≥0∞}
    (hB : Measurable (Function.uncurry B)) (t : ℝ) :
    Measurable (Function.uncurry fun z r => ∫⁻ y, hk (t - r) (z - y) * (V y * B r y)) :=
  Measurable.lintegral_prod_right'
    (f := fun w : (ℝ × ℝ) × ℝ => hk (t - w.1.2) (w.1.1 - w.2) * (V w.2 * B w.1.2 w.2))
    ((measurable_hk_uncurry.comp ((measurable_const.sub measurable_fst.snd).prodMk
      (measurable_fst.fst.sub measurable_snd))).mul
      ((hV.comp measurable_snd).mul (hB.comp (measurable_fst.snd.prodMk measurable_snd))))

/-- Translation of a set integral over `(0, s]` to `(t, t + s]`. -/
lemma setLIntegral_Ioc_add (F : ℝ → ℝ≥0∞) (t s : ℝ) :
    ∫⁻ r in Ioc 0 s, F (t + r) = ∫⁻ r in Ioc t (t + s), F r := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  have h : ∀ r, (Ioc 0 s).indicator (fun r => F (t + r)) r = (Ioc t (t + s)).indicator F (t + r) := by
    intro r
    by_cases hr : r ∈ Ioc 0 s
    · have hr' : t + r ∈ Ioc t (t + s) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      simp [Set.indicator, hr, hr']
    · have hr' : t + r ∉ Ioc t (t + s) := fun h' => hr ⟨by linarith [h'.1], by linarith [h'.2]⟩
      simp [Set.indicator, hr, hr']
  simp_rw [h]
  exact lintegral_add_left_eq_self (fun r => (Ioc t (t + s)).indicator F r) t

/-- Moving the heat semigroup through the Duhamel integral:
`P_s ∫_{(0,t]} P_{t−r}(G r) dr = ∫_{(0,t]} P_{t+s−r}(G r) dr`. -/
lemma heat_duhamel_comm (hV : Measurable V) {B : ℝ → ℝ → ℝ≥0∞}
    (hB : Measurable (Function.uncurry B)) {s t : ℝ} (hs : 0 < s) (x : ℝ) :
    ∫⁻ z, hk s (x - z) * ∫⁻ r in Ioc 0 t, ∫⁻ y, hk (t - r) (z - y) * (V y * B r y)
      = ∫⁻ r in Ioc 0 t, ∫⁻ y, hk (t + s - r) (x - y) * (V y * B r y) := by
  have h1 : ∀ z, hk s (x - z) * ∫⁻ r in Ioc 0 t, ∫⁻ y, hk (t - r) (z - y) * (V y * B r y)
      = ∫⁻ r in Ioc 0 t, hk s (x - z) * ∫⁻ y, hk (t - r) (z - y) * (V y * B r y) := fun z =>
    (lintegral_const_mul _ (measurable_duhamel_inner hV hB t z)).symm
  have hmeas : Measurable (Function.uncurry fun z r =>
      hk s (x - z) * ∫⁻ y, hk (t - r) (z - y) * (V y * B r y)) :=
    ((measurable_hk_sub s x).comp measurable_fst).mul (measurable_duhamel_inner₂ hV hB t)
  simp_rw [h1]
  rw [lintegral_lintegral_swap hmeas.aemeasurable, setLIntegral_congr Ioo_ae_eq_Ioc.symm,
    setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hg : Measurable fun y => V y * B r y :=
    hV.mul (hB.comp (measurable_const.prodMk measurable_id))
  rw [heat_heat hs (sub_pos.mpr hr.2) hg]
  congr 1
  funext y
  congr 2
  ring

/-- Homogeneity of the Dyson terms in the datum (`a ≠ ⊤`). -/
theorem dysonTerm_const_mul (V g : ℝ → ℝ≥0∞) {a : ℝ≥0∞} (ha : a ≠ ⊤) (N : ℕ) :
    ∀ s x, dysonTerm V (fun y => a * g y) N s x = a * dysonTerm V g N s x := by
  induction N with
  | zero =>
    intro s x
    simp only [dysonTerm_zero]
    rw [← lintegral_const_mul' _ _ ha]
    exact lintegral_congr fun y => by ring
  | succ N ih =>
    intro s x
    simp only [dysonTerm_succ]
    rw [← lintegral_const_mul' _ _ ha]
    refine lintegral_congr fun r => ?_
    rw [← lintegral_const_mul' _ _ ha]
    refine lintegral_congr fun y => ?_
    rw [ih r y]
    ring

theorem dysonSum_const_mul (V g : ℝ → ℝ≥0∞) {a : ℝ≥0∞} (ha : a ≠ ⊤) (s x : ℝ) :
    dysonSum V (fun y => a * g y) s x = a * dysonSum V g s x := by
  simp only [dysonSum, dysonTerm_const_mul V g ha, ENNReal.tsum_mul_left]

/-- Countable additivity of the Dyson terms in the datum. -/
theorem dysonTerm_tsum (hV : Measurable V) {g : ℕ → ℝ → ℝ≥0∞} (hg : ∀ k, Measurable (g k))
    (N : ℕ) : ∀ s x, dysonTerm V (fun y => ∑' k, g k y) N s x = ∑' k, dysonTerm V (g k) N s x := by
  induction N with
  | zero =>
    intro s x
    simp only [dysonTerm_zero]
    have hm : ∀ k, Measurable fun y => hk s (x - y) * g k y := fun k =>
      (measurable_hk_sub s x).mul (hg k)
    rw [← lintegral_tsum fun k => (hm k).aemeasurable]
    exact lintegral_congr fun y => by rw [ENNReal.tsum_mul_left]
  | succ N ih =>
    intro s x
    simp only [dysonTerm_succ]
    have hB : ∀ k, Measurable (Function.uncurry (dysonTerm V (g k) N)) := fun k =>
      measurable_dysonTerm hV (hg k) N
    rw [← lintegral_tsum fun k => (measurable_duhamel_inner hV (hB k) s x).aemeasurable]
    refine lintegral_congr fun r => ?_
    rw [← lintegral_tsum fun k => (measurable_inner_y hV (hB k) (s - r) x r).aemeasurable]
    refine lintegral_congr fun y => ?_
    rw [ih r y, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]

/-- **Semigroup law for the Dyson terms.** For measurable `V, f ≥ 0` and `s, t > 0`:
`A_M(t + s) = ∑_{j=0}^{M} A_j^{[A_{M−j}(t)]}(s)`. -/
theorem dysonTerm_add {f : ℝ → ℝ≥0∞} (hV : Measurable V) (hf : Measurable f)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (M : ℕ) (x : ℝ) :
    dysonTerm V f M (t + s) x =
      ∑ j ∈ Finset.range (M + 1), dysonTerm V (fun y => dysonTerm V f (M - j) t y) j s x := by
  have hg : ∀ k, Measurable fun y => dysonTerm V f k t y := fun k =>
    (measurable_dysonTerm hV hf k).comp (measurable_const.prodMk measurable_id)
  induction M generalizing s x with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, dysonTerm_zero]
    rw [heat_heat hs ht hf, add_comm]
  | succ M ih =>
    -- split `(0, t + s] = (0, t] ∪ (t, t + s]`
    have hsplit : Ioc 0 (t + s) = Ioc 0 t ∪ Ioc t (t + s) :=
      (Ioc_union_Ioc_eq_Ioc ht.le (by linarith)).symm
    have hdisj : Disjoint (Ioc 0 t) (Ioc t (t + s)) := Ioc_disjoint_Ioc_of_le le_rfl
    rw [dysonTerm_succ, hsplit, lintegral_union measurableSet_Ioc hdisj]
    -- the first piece is `P_s A_{M+1}(t)`
    have hfirst : ∫⁻ r in Ioc 0 t, ∫⁻ y, hk (t + s - r) (x - y) * (V y * dysonTerm V f M r y)
        = dysonTerm V (fun y => dysonTerm V f (M + 1) t y) 0 s x := by
      rw [dysonTerm_zero]
      simp only [dysonTerm_succ]
      exact (heat_duhamel_comm hV (measurable_dysonTerm hV hf M) hs x).symm
    -- the second piece, by the induction hypothesis
    have hsecond : ∫⁻ r in Ioc t (t + s), ∫⁻ y, hk (t + s - r) (x - y) * (V y * dysonTerm V f M r y)
        = ∑ j ∈ Finset.range (M + 1),
            dysonTerm V (fun y => dysonTerm V f (M - j) t y) (j + 1) s x := by
      rw [← setLIntegral_Ioc_add (fun r => ∫⁻ y, hk (t + s - r) (x - y) *
        (V y * dysonTerm V f M r y)) t s]
      have hB : ∀ j, Measurable (Function.uncurry
          (dysonTerm V (fun y => dysonTerm V f (M - j) t y) j)) := fun j =>
        measurable_dysonTerm hV (hg (M - j)) j
      calc ∫⁻ r in Ioc 0 s, ∫⁻ y, hk (t + s - (t + r)) (x - y) * (V y * dysonTerm V f M (t + r) y)
          = ∫⁻ r in Ioc 0 s, ∑ j ∈ Finset.range (M + 1), ∫⁻ y, hk (s - r) (x - y) *
              (V y * dysonTerm V (fun y => dysonTerm V f (M - j) t y) j r y) := by
            refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
            rw [← lintegral_finsetSum _ fun j _ => measurable_inner_y hV (hB j) (s - r) x r]
            refine lintegral_congr fun y => ?_
            rw [ih hr.1 y, Finset.mul_sum, Finset.mul_sum, show t + s - (t + r) = s - r by ring]
        _ = ∑ j ∈ Finset.range (M + 1),
              dysonTerm V (fun y => dysonTerm V f (M - j) t y) (j + 1) s x := by
            rw [lintegral_finsetSum _ fun j _ => measurable_duhamel_inner hV (hB j) s x]
            rfl
    rw [hfirst, hsecond, Finset.sum_range_succ' _ (M + 1)]
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [add_comm]

/-- `∑_M ∑_{j ≤ M} F j (M − j) = ∑_j ∑_k F j k` in `ℝ≥0∞`. -/
lemma tsum_sum_range_sub (F : ℕ → ℕ → ℝ≥0∞) :
    ∑' M, ∑ j ∈ Finset.range (M + 1), F j (M - j) = ∑' j, ∑' k, F j k := by
  rw [← tsum_prod, ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).tsum_eq, tsum_sigma']
  refine tsum_congr fun M => ?_
  have h1 := Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => F j k) M
  have h2 := Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal M) (fun p : ℕ × ℕ => F p.1 p.2)
  exact h1.symm.trans h2.symm

/-- **Semigroup law for the Dyson series**, in `ℝ≥0∞`: for measurable `V, f ≥ 0`, `s, t > 0`,
`dysonSum V f (t + s) = dysonSum V (dysonSum V f t) s`. -/
theorem dysonSum_add {f : ℝ → ℝ≥0∞} (hV : Measurable V) (hf : Measurable f)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    dysonSum V f (t + s) x = dysonSum V (fun y => dysonSum V f t y) s x := by
  have hg : ∀ k, Measurable fun y => dysonTerm V f k t y := fun k =>
    (measurable_dysonTerm hV hf k).comp (measurable_const.prodMk measurable_id)
  simp only [dysonSum]
  simp_rw [dysonTerm_add hV hf hs ht, dysonTerm_tsum hV hg]
  exact tsum_sum_range_sub fun j k => dysonTerm V (fun y => dysonTerm V f k t y) j s x

end DysonLaw

/-! ## Continuity in `x` (strong Feller property) -/

section Continuity

/-- Gaussian domination: for `|x − x₀| ≤ 1`,
`p_u(x − y) ≤ (4πu)^{−1/2} e^{1/(4u)} e^{−(x₀ − y)²/(8u)}`. -/
lemma heatKernel_le_shift {u : ℝ} (hu : 0 < u) {x x₀ : ℝ} (hx : |x - x₀| ≤ 1) (y : ℝ) :
    heatKernel u (x - y)
      ≤ (Real.sqrt (4 * Real.pi * u))⁻¹ * Real.exp (1 / (4 * u))
          * Real.exp (-(1 / (8 * u)) * (x₀ - y) ^ 2) := by
  suffices h : Real.exp (-(x - y) ^ 2 / (4 * u))
      ≤ Real.exp (1 / (4 * u)) * Real.exp (-(1 / (8 * u)) * (x₀ - y) ^ 2) by
    unfold heatKernel
    rw [mul_assoc (Real.sqrt (4 * Real.pi * u))⁻¹]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Real.sqrt_nonneg _))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hq : (x₀ - x) ^ 2 ≤ 1 := by
    have := sq_abs (x₀ - x)
    rw [abs_sub_comm] at this
    nlinarith [abs_nonneg (x - x₀)]
  have key : (x₀ - y) ^ 2 ≤ 2 * (x - y) ^ 2 + 2 := by
    nlinarith [sq_nonneg (x - y - (x₀ - x))]
  have heq : 1 / (4 * u) + -(1 / (8 * u)) * (x₀ - y) ^ 2 - (-(x - y) ^ 2 / (4 * u))
      = (2 + 2 * (x - y) ^ 2 - (x₀ - y) ^ 2) / (8 * u) := by
    field_simp
    ring
  have : 0 ≤ (2 + 2 * (x - y) ^ 2 - (x₀ - y) ^ 2) / (8 * u) :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- Convolution with the heat kernel maps bounded measurable `G ≥ 0` to continuous functions. -/
theorem continuous_heat_conv {u : ℝ} (hu : 0 < u) {G : ℝ → ℝ≥0∞} (hG : Measurable G)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hGC : ∀ y, G y ≤ C) :
    Continuous fun x => ∫⁻ y, hk u (x - y) * G y := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set B : ℝ := (Real.sqrt (4 * Real.pi * u))⁻¹ * Real.exp (1 / (4 * u)) with hB
  have hint : Integrable fun y : ℝ => B * Real.exp (-(1 / (8 * u)) * (x₀ - y) ^ 2) := by
    have h1 : Integrable fun y : ℝ => Real.exp (-(1 / (8 * u)) * y ^ 2) :=
      integrable_exp_neg_mul_sq (by positivity)
    exact (h1.comp_sub_left x₀).const_mul B
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun y => ENNReal.ofReal (B * Real.exp (-(1 / (8 * u)) * (x₀ - y) ^ 2)) * C)
    (Eventually.of_forall fun x => (measurable_hk_sub u x).mul hG) ?_ ?_ ?_
  · have hball : ∀ᶠ x in 𝓝 x₀, |x - x₀| ≤ 1 := by
      filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
      exact (Real.dist_eq x x₀ ▸ (Metric.mem_ball.mp hx)).le
    filter_upwards [hball] with x hx
    refine Eventually.of_forall fun y => ?_
    gcongr
    · exact ENNReal.ofReal_le_ofReal (heatKernel_le_shift hu hx y)
    · exact hGC y
  · rw [lintegral_mul_const' _ _ hC]
    exact ENNReal.mul_ne_top hint.lintegral_lt_top.ne hC
  · refine Eventually.of_forall fun y => ?_
    have hc : Continuous fun x => hk u (x - y) :=
      ENNReal.continuous_ofReal.comp ((continuous_heatKernel u).comp
        (continuous_id.sub continuous_const))
    exact ENNReal.Tendsto.mul_const (hc.tendsto x₀) (Or.inr (ne_top_of_le_ne_top hC (hGC y)))

variable {V f : ℝ → ℝ≥0∞}

/-- The Dyson terms are continuous in `x` for `s > 0` (`V ≤ 2`, `f ≤ M`, both measurable). -/
theorem continuous_dysonTerm (hV : Measurable V) (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hV2 : ∀ y, V y ≤ 2) (hfM : ∀ y, f y ≤ ENNReal.ofReal M) (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous (dysonTerm V f N s) := by
  cases N with
  | zero =>
    have : dysonTerm V f 0 s = fun x => ∫⁻ y, hk s (x - y) * f y := rfl
    rw [this]
    exact continuous_heat_conv hs hf ENNReal.ofReal_ne_top hfM
  | succ N =>
    have hB := measurable_dysonTerm hV hf N
    set C : ℝ≥0∞ := 2 * ENNReal.ofReal (M * ((2 * s) ^ N / N.factorial)) with hCdef
    have hCtop : C ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    have hGr : ∀ r ∈ Ioc 0 s, ∀ y, V y * dysonTerm V f N r y ≤ C := by
      intro r hr y
      have h1 := dysonTerm_le hM hV2 hfM N r hr.1.le y
      have h2 : ENNReal.ofReal (M * ((2 * r) ^ N / N.factorial))
          ≤ ENNReal.ofReal (M * ((2 * s) ^ N / N.factorial)) := by
        apply ENNReal.ofReal_le_ofReal
        have : (2 * r) ^ N ≤ (2 * s) ^ N := pow_le_pow_left₀ (by linarith [hr.1]) (by linarith [hr.2]) N
        gcongr
      exact mul_le_mul' (hV2 y) (h1.trans h2)
    have : dysonTerm V f (N + 1) s
        = fun x => ∫⁻ r in Ioc 0 s, ∫⁻ y, hk (s - r) (x - y) * (V y * dysonTerm V f N r y) := rfl
    rw [this, continuous_iff_continuousAt]
    intro x₀
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun x => measurable_duhamel_inner hV hB s x) ?_ ?_ ?_
    · refine Eventually.of_forall fun x => (ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun r hr => heat_le _ _ (hGr r hr))
    · rw [setLIntegral_const, Real.volume_Ioc]
      exact ENNReal.mul_ne_top hCtop ENNReal.ofReal_ne_top
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr => ?_)
      rcases lt_or_eq_of_le hr.2 with hrs | hrs
      · exact (continuous_heat_conv (sub_pos.mpr hrs)
          (hV.mul (hB.comp (measurable_const.prodMk measurable_id))) hCtop (hGr r hr)).tendsto x₀
      · have h0 : ∀ x, ∫⁻ y, hk (s - r) (x - y) * (V y * dysonTerm V f N r y) = 0 := by
          intro x
          rw [hrs, sub_self]
          simp [hk, heatKernel_of_nonpos le_rfl]
        simp_rw [h0]
        exact tendsto_const_nhds

/-- The real part of the Dyson series is continuous in `x` for `s > 0`. -/
theorem continuous_dysonSum_toReal (hV : Measurable V) (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hV2 : ∀ y, V y ≤ 2) (hfM : ∀ y, f y ≤ ENNReal.ofReal M) {s : ℝ} (hs : 0 < s) :
    Continuous fun x => (dysonSum V f s x).toReal := by
  have hle := fun N x => dysonTerm_le hM hV2 hfM N s hs.le x
  have hne : ∀ N x, dysonTerm V f N s x ≠ ⊤ := fun N x =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle N x)
  have heq : (fun x => (dysonSum V f s x).toReal)
      = fun x => ∑' N, (dysonTerm V f N s x).toReal := by
    funext x
    rw [dysonSum, ENNReal.tsum_toReal_eq fun N => hne N x]
  rw [heq]
  have hsum : Summable fun N : ℕ => M * ((2 * s) ^ N / N.factorial) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * s)
    exact (h.mul_left M).summable
  refine continuous_tsum (fun N => ?_) hsum (fun N x => ?_)
  · exact ENNReal.continuousOn_toReal.comp_continuous
      (continuous_dysonTerm hV hf hM hV2 hfM N hs) fun x => hne N x
  · rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hle N x)

end Continuity

/-! ## The semigroup `heatSG` -/

section HeatSG

lemma ofReal_le_ofReal_max {f : ℝ → ℝ} {M : ℝ} (hfM : ∀ y, f y ≤ M) (y : ℝ) :
    ENNReal.ofReal (f y) ≤ ENNReal.ofReal (max M 0) :=
  ENNReal.ofReal_le_ofReal ((hfM y).trans (le_max_left _ _))

lemma dysonSum_shiftedPot_ne_top' {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) {f : ℝ → ℝ} {M : ℝ}
    (hfM : ∀ y, f y ≤ M) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    dysonSum (shiftedPot c) (fun y => ENNReal.ofReal (f y)) t x ≠ ⊤ :=
  dysonSum_ne_top (le_max_right M 0) (shiftedPot_le_two hc) (ofReal_le_ofReal_max hfM) ht x

lemma heatSG_nonneg (t : ℝ) (f : ℝ → ℝ) (c : ℝ →ᵇ ℝ) (x : ℝ) : 0 ≤ heatSG t f c x :=
  mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg

/-- `0 ≤ e^{tL_c} f ≤ M e^{t}` for `‖c‖ ≤ 1`, `f ≤ M`. -/
theorem heatSG_le {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ y, f y ≤ M) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : heatSG t f c x ≤ M * Real.exp t := by
  unfold heatSG
  have h := dysonSum_le hM (shiftedPot_le_two hc) (fun y => ENNReal.ofReal_le_ofReal (hfM y)) ht x
  have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) h
  calc Real.exp (-t) * _ ≤ Real.exp (-t) * (M * Real.exp (2 * t)) := by gcongr
    _ = M * Real.exp t := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf

/-- For `t > 0` and `‖c‖ ≤ 1`, `x ↦ e^{tL_c} f(x)` is continuous for every measurable `f`
bounded above. -/
theorem continuous_heatSG {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) {f : ℝ → ℝ} (hfm : Measurable f) {M : ℝ}
    (hfM : ∀ y, f y ≤ M) {t : ℝ} (ht : 0 < t) : Continuous (heatSG t f c) :=
  continuous_const.mul (continuous_dysonSum_toReal (measurable_shiftedPot c)
    (ENNReal.measurable_ofReal.comp hfm) (le_max_right M 0) (shiftedPot_le_two hc)
    (ofReal_le_ofReal_max hfM) ht)

/-- `e^{tL_c} f` as a bounded continuous function (for `t > 0`, `‖c‖ ≤ 1`; `0` otherwise). -/
noncomputable def heatSGBounded (t : ℝ) (f c : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  if h : 0 < t ∧ ‖c‖ ≤ 1 then
    BoundedContinuousFunction.mkOfBound
      ⟨heatSG t f c, continuous_heatSG h.2 f.continuous.measurable
        (fun y => (le_abs_self _).trans (abs_apply_le_norm f y)) h.1⟩
      (‖f‖ * Real.exp t) fun x y => by
        have hx := heatSG_le h.2 (norm_nonneg f)
          (fun y => (le_abs_self _).trans (abs_apply_le_norm f y)) h.1.le x
        have hy := heatSG_le h.2 (norm_nonneg f)
          (fun y => (le_abs_self _).trans (abs_apply_le_norm f y)) h.1.le y
        have hx0 := heatSG_nonneg t f c x
        have hy0 := heatSG_nonneg t f c y
        change dist (heatSG t f c x) (heatSG t f c y) ≤ _
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith
  else 0

theorem heatSGBounded_apply {t : ℝ} (ht : 0 < t) (f : ℝ →ᵇ ℝ) {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1)
    (x : ℝ) : heatSGBounded t f c x = heatSG t f c x := by
  simp only [heatSGBounded, ht, hc, and_self, ↓reduceDIte]
  rfl

theorem heatSGBounded_nonneg (t : ℝ) (f c : ℝ →ᵇ ℝ) (x : ℝ) : 0 ≤ heatSGBounded t f c x := by
  by_cases h : 0 < t ∧ ‖c‖ ≤ 1
  · rw [heatSGBounded_apply h.1 f h.2]; exact heatSG_nonneg t f c x
  · simp [heatSGBounded, h]

/-- **Semigroup law** `e^{(t+s)L_c} f = e^{sL_c}(e^{tL_c} f)` for `‖c‖ ≤ 1`, `s, t > 0`, and every
measurable `f` bounded above, on the Dyson-series definition `heatSG`. -/
theorem heatSG_add' {c : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) {f : ℝ → ℝ} (hfm : Measurable f) {M : ℝ}
    (hfM : ∀ y, f y ≤ M) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    heatSG (t + s) f c x = heatSG s (heatSG t f c) c x := by
  set V := shiftedPot c
  set F : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (f y) with hF
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp hfm
  have hfin : ∀ y, dysonSum V F t y ≠ ⊤ := fun y => dysonSum_shiftedPot_ne_top' hc hfM ht.le y
  have h1 : (fun y => ENNReal.ofReal (heatSG t f c y))
      = fun y => ENNReal.ofReal (Real.exp (-t)) * dysonSum V F t y := by
    funext y
    unfold heatSG
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (hfin y)]
  have lhs : heatSG (t + s) f c x = Real.exp (-(t + s)) * (dysonSum V F (t + s) x).toReal := rfl
  have rhs : heatSG s (heatSG t f c) c x
      = Real.exp (-s) * (dysonSum V (fun y => ENNReal.ofReal (heatSG t f c y)) s x).toReal := rfl
  rw [lhs, rhs, h1, dysonSum_const_mul V _ ENNReal.ofReal_ne_top, ← dysonSum_add (measurable_shiftedPot c) hFm
    hs ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← mul_assoc,
    ← Real.exp_add]
  congr 1
  ring_nf

/-- **Semigroup law on `ℝ →ᵇ ℝ`.** For `‖c‖ ≤ 1`, `f ∈ C_b(ℝ)` and `s, t > 0`:
`heatSG (t + s) f c x = heatSG s (heatSGBounded t f c) c x`. -/
theorem heatSG_add {c f : ℝ →ᵇ ℝ} (hc : ‖c‖ ≤ 1) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    heatSG (t + s) f c x = heatSG s (heatSGBounded t f c) c x := by
  have : (⇑(heatSGBounded t f c)) = heatSG t f c := funext (heatSGBounded_apply ht f hc)
  rw [this]
  exact heatSG_add' hc f.continuous.measurable
    (fun y => (le_abs_self _).trans (abs_apply_le_norm f y)) hs ht x

end HeatSG

end RemizovProblem30SemigroupLaw
