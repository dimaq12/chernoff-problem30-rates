import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# Partial results around Remizov's Problem 30 (geometric Chernoff rates)

Abstract pieces used in `REMIZOV_PROBLEM30_THEORY_RU.md`. None of these statements is
Problem 30 itself; they are lemmas about rates of convergence of sequences of operators.

**Results.**
1. Rate-set dichotomy. For bounded linear maps `T n : E → F` and a rate `ρ n ≥ 0`, the set
   `rateSet T ρ = {f | ∃ M, ∀ n, ‖T n f‖ ≤ M ρ n}` is a linear-type set which is either the whole
   space or meagre (`rateSet_eq_univ_or_isMeagre`). No completeness is needed.
2. If `E` is complete, `ρ n > 0` and `rateSet T ρ = univ`, then `‖T n‖ ≤ C ρ n`
   (`opNorm_rate_of_rateSet_eq_univ`, Banach–Steinhaus).
3. Hence, if `‖T n‖ ≥ κ > 0` for all `n` and `ρ n → 0`, the rate set is meagre
   (`isMeagre_rateSet_of_norm_ge`). Applied to Chernoff errors `T n = e^{tL} - S(t/n)^n`
   with atomic product kernels, the dense subspace `D` of Problem 30 must be meagre.
4. `norm_pow_sub_pow_le`: telescoping `‖aⁿ - bⁿ‖ ≤ n ‖a - b‖` in a normed ring when
   `‖a‖ ≤ 1` and all `‖bᵏ‖ ≤ 1` (stability transfer for Fourier symbols).
5. `eventually_superGeometric`, `superGeometric_rate`: an error bound `C n (A/n)ⁿ`
   (growing-order one-step errors with `m ≥ n`) is faster than every geometric rate.
6. `half_norm_sub_le_max`: indistinguishability; if two problems receive the same
   approximation `y`, one of the two errors is at least half the distance of the targets.
7. `rateSet_eventually_iff`: for a positive rate `ρ`, a bound `‖T n f‖ ≤ M ρ n` for all
   `n ≥ n₀` (the form "for all `n ≥ n₀`" of Problem 30, arXiv:2410.00416v2) is equivalent to
   membership in `rateSet T ρ` (bound for all `n`).
-/

namespace RemizovProblem30Partial

open Filter Topology Set

section RateSet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Vectors on which the maps `T n` decay at rate `O(ρ n)`. -/
def rateSet (T : ℕ → E →L[ℝ] F) (ρ : ℕ → ℝ) : Set E :=
  {f | ∃ M : ℝ, ∀ n, ‖T n f‖ ≤ M * ρ n}

/-- The level sets `{f | ∀ n, ‖T n f‖ ≤ M ρ n}` with integer `M`. -/
def rateLevel (T : ℕ → E →L[ℝ] F) (ρ : ℕ → ℝ) (M : ℕ) : Set E :=
  {f | ∀ n, ‖T n f‖ ≤ (M : ℝ) * ρ n}

theorem isClosed_rateLevel (T : ℕ → E →L[ℝ] F) (ρ : ℕ → ℝ) (M : ℕ) :
    IsClosed (rateLevel T ρ M) := by
  have : rateLevel T ρ M = ⋂ n, {f | ‖T n f‖ ≤ (M : ℝ) * ρ n} := by
    ext f; simp [rateLevel]
  rw [this]
  exact isClosed_iInter fun n =>
    isClosed_le (continuous_norm.comp (T n).continuous) continuous_const

theorem rateSet_eq_iUnion (T : ℕ → E →L[ℝ] F) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n) :
    rateSet T ρ = ⋃ M : ℕ, rateLevel T ρ M := by
  ext f
  simp only [rateSet, rateLevel, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨N, hN⟩ := exists_nat_ge M
    exact ⟨N, fun n => (hM n).trans (mul_le_mul_of_nonneg_right hN (hρ n))⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, hN⟩

/-- A ball inside one level set forces the rate on the whole space. -/
theorem rateSet_eq_univ_of_ball (T : ℕ → E →L[ℝ] F) (ρ : ℕ → ℝ) {M : ℕ} {f₀ : E} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball f₀ r ⊆ rateLevel T ρ M) : rateSet T ρ = univ := by
  have h0 : ∀ g : E, ‖g‖ < r → ∀ n, ‖T n g‖ ≤ (M : ℝ) * ρ n := by
    intro g hg n
    have h1 : f₀ + g ∈ Metric.ball f₀ r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hg
    have h2 : f₀ - g ∈ Metric.ball f₀ r := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_neg] using hg
    have e1 := hball h1 n
    have e2 := hball h2 n
    have hrepr : T n g = (1 / 2 : ℝ) • (T n (f₀ + g) - T n (f₀ - g)) := by
      rw [map_add, map_sub]
      module
    calc ‖T n g‖ = (1 / 2) * ‖T n (f₀ + g) - T n (f₀ - g)‖ := by
          rw [hrepr, norm_smul]; norm_num
      _ ≤ (1 / 2) * (‖T n (f₀ + g)‖ + ‖T n (f₀ - g)‖) := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (1 / 2) * ((M : ℝ) * ρ n + (M : ℝ) * ρ n) := by gcongr
      _ = (M : ℝ) * ρ n := by ring
  refine eq_univ_of_forall fun f => ?_
  by_cases hf : f = 0
  · refine ⟨0, fun n => ?_⟩
    simp [hf]
  · have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    set c : ℝ := 2 * ‖f‖ / r with hc
    have hcpos : 0 < c := by positivity
    set g : E := c⁻¹ • f with hg
    have hgnorm : ‖g‖ < r := by
      rw [hg, norm_smul, norm_inv, Real.norm_of_nonneg hcpos.le, hc]
      field_simp
      nlinarith
    refine ⟨c * M, fun n => ?_⟩
    have hfg : f = c • g := by
      rw [hg, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
    calc ‖T n f‖ = c * ‖T n g‖ := by
          rw [hfg, map_smul, norm_smul, Real.norm_of_nonneg hcpos.le]
      _ ≤ c * ((M : ℝ) * ρ n) := by gcongr; exact h0 g hgnorm n
      _ = c * M * ρ n := by ring

/-- **Rate-set dichotomy.** The set of vectors with rate `O(ρ)` is everything or meagre. -/
theorem rateSet_eq_univ_or_isMeagre (T : ℕ → E →L[ℝ] F) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n) :
    rateSet T ρ = univ ∨ IsMeagre (rateSet T ρ) := by
  by_cases h : ∃ M : ℕ, (interior (rateLevel T ρ M)).Nonempty
  · obtain ⟨M, x, hx⟩ := h
    have hnhds : rateLevel T ρ M ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    exact Or.inl (rateSet_eq_univ_of_ball T ρ hr hball)
  · push Not at h
    right
    rw [rateSet_eq_iUnion T ρ hρ]
    refine isMeagre_iUnion fun M => ?_
    refine IsNowhereDense.isMeagre ?_
    rw [(isClosed_rateLevel T ρ M).isNowhereDense_iff]
    exact h M

/-- If the rate holds for every vector of a Banach space, it holds in operator norm. -/
theorem opNorm_rate_of_rateSet_eq_univ [CompleteSpace E] (T : ℕ → E →L[ℝ] F) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 < ρ n) (h : rateSet T ρ = univ) : ∃ C : ℝ, ∀ n, ‖T n‖ ≤ C * ρ n := by
  let g : ℕ → E →L[ℝ] F := fun n => (ρ n)⁻¹ • T n
  have hpt : ∀ x, ∃ C, ∀ n, ‖g n x‖ ≤ C := by
    intro x
    have hx : x ∈ rateSet T ρ := h ▸ mem_univ x
    obtain ⟨M, hM⟩ := hx
    refine ⟨M, fun n => ?_⟩
    have hp := hρ n
    have happ : g n x = (ρ n)⁻¹ • T n x := rfl
    rw [happ, norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp]
    linarith [hM n, mul_comm M (ρ n)]
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨C, fun n => ?_⟩
  have hp := hρ n
  have hT : T n = ρ n • g n := by
    simp only [g, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  rw [hT, norm_smul, Real.norm_of_nonneg hp.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC n) hp.le

/-- **No operator-norm convergence ⇒ the rate set is meagre.** If `‖T n‖ ≥ κ > 0` and
`ρ n → 0`, the vectors with rate `O(ρ)` form a meagre set. -/
theorem isMeagre_rateSet_of_norm_ge [CompleteSpace E] (T : ℕ → E →L[ℝ] F) (ρ : ℕ → ℝ)
    (hρ : ∀ n, 0 < ρ n) (hρ0 : Tendsto ρ atTop (𝓝 0)) {κ : ℝ} (hκ : 0 < κ)
    (hlow : ∀ n, κ ≤ ‖T n‖) : IsMeagre (rateSet T ρ) := by
  rcases rateSet_eq_univ_or_isMeagre T ρ (fun n => (hρ n).le) with h | h
  · exfalso
    obtain ⟨C, hC⟩ := opNorm_rate_of_rateSet_eq_univ T ρ hρ h
    have hlim : Tendsto (fun n => C * ρ n) atTop (𝓝 0) := by
      simpa using hρ0.const_mul C
    have hev : ∀ᶠ n in atTop, C * ρ n < κ := hlim.eventually (gt_mem_nhds hκ)
    obtain ⟨n, hn⟩ := hev.exists
    linarith [hlow n, hC n]
  · exact h

end RateSet

section Telescoping

/-- `‖aⁿ - bⁿ‖ ≤ n ‖a - b‖` when `‖a‖ ≤ 1` and all powers of `b` have norm `≤ 1`. -/
theorem norm_pow_sub_pow_le {R : Type*} [NormedRing R] (a b : R) (ha : ‖a‖ ≤ 1)
    (hb : ∀ k : ℕ, ‖b ^ k‖ ≤ 1) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [hid]
    calc ‖a * (a ^ n - b ^ n) + (a - b) * b ^ n‖
        ≤ ‖a * (a ^ n - b ^ n)‖ + ‖(a - b) * b ^ n‖ := norm_add_le _ _
      _ ≤ ‖a‖ * ‖a ^ n - b ^ n‖ + ‖a - b‖ * ‖b ^ n‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * (n * ‖a - b‖) + ‖a - b‖ * 1 := by
          gcongr
          exact hb n
      _ = ((n + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

end Telescoping

section SuperGeometric

/-- For `n ≥ 2Aq` one has `n (A/n)ⁿ qⁿ ≤ 1`. -/
theorem eventually_superGeometric (A q : ℝ) (hA : 0 ≤ A) (hq : 0 ≤ q) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * (A / n) ^ n * q ^ n ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * A * q)
  refine eventually_atTop.mpr ⟨max N 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right N 1) hn
  have hnN : 2 * A * q ≤ n := hN.trans (by exact_mod_cast le_trans (le_max_left N 1) hn)
  have hnpos : (0 : ℝ) < n := by linarith
  have hbase0 : 0 ≤ A / n * q := by positivity
  have hbase : A / n * q ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hnpos]; linarith
  have hpow : (A / n) ^ n * q ^ n ≤ (1 / 2 : ℝ) ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hbase0 hbase n
  have h2 : (n : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 := by
    have hlt : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    rw [one_div, inv_pow]
    rw [mul_inv_le_iff₀ (by positivity)]
    linarith
  calc (n : ℝ) * (A / n) ^ n * q ^ n = (n : ℝ) * ((A / n) ^ n * q ^ n) := by ring
    _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ n := by gcongr
    _ ≤ 1 := h2

/-- An error bound `e n ≤ C n (A/n)ⁿ` is faster than every geometric rate: for each `q > 0`,
eventually `e n ≤ C (q⁻¹)ⁿ`. -/
theorem superGeometric_rate (e : ℕ → ℝ) (A C q : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hq : 0 < q)
    (he : ∀ n, e n ≤ C * ((n : ℝ) * (A / n) ^ n)) :
    ∀ᶠ n : ℕ in atTop, e n ≤ C * (q⁻¹) ^ n := by
  filter_upwards [eventually_superGeometric A q hA hq.le] with n hn
  have hqn : 0 < q ^ n := pow_pos hq n
  have key : (n : ℝ) * (A / n) ^ n ≤ (q⁻¹) ^ n := by
    have hrw : (n : ℝ) * (A / n) ^ n = ((n : ℝ) * (A / n) ^ n * q ^ n) * (q ^ n)⁻¹ := by
      field_simp
    rw [hrw, inv_pow]
    calc ((n : ℝ) * (A / n) ^ n * q ^ n) * (q ^ n)⁻¹ ≤ 1 * (q ^ n)⁻¹ := by
          gcongr
      _ = (q ^ n)⁻¹ := one_mul _
  exact (he n).trans (mul_le_mul_of_nonneg_left key hC)

end SuperGeometric

section Indistinguishable

/-- If two targets `x₁, x₂` receive the same approximation `y`, one of the two errors is at
least `‖x₁ - x₂‖ / 2`. -/
theorem half_norm_sub_le_max {F : Type*} [NormedAddCommGroup F] (x₁ x₂ y : F) :
    ‖x₁ - x₂‖ / 2 ≤ max ‖x₁ - y‖ ‖x₂ - y‖ := by
  have h : ‖x₁ - x₂‖ ≤ ‖x₁ - y‖ + ‖x₂ - y‖ := by
    calc ‖x₁ - x₂‖ = ‖(x₁ - y) - (x₂ - y)‖ := by abel_nf
      _ ≤ ‖x₁ - y‖ + ‖x₂ - y‖ := norm_sub_le _ _
  have := le_max_left ‖x₁ - y‖ ‖x₂ - y‖
  have := le_max_right ‖x₁ - y‖ ‖x₂ - y‖
  linarith

end Indistinguishable

section EventualRate

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Eventual rate ⇔ rate.** If `ρ n > 0` for all `n`, then a bound `‖T n f‖ ≤ M ρ n` for all
`n ≥ n₀` holds for some `M` if and only if `f ∈ rateSet T ρ` (a bound for all `n`). -/
theorem rateSet_eventually_iff (T : ℕ → E →L[ℝ] F) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (n₀ : ℕ) (f : E) :
    (∃ M : ℝ, ∀ n, n₀ ≤ n → ‖T n f‖ ≤ M * ρ n) ↔ f ∈ rateSet T ρ := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨max M 0 + ∑ k ∈ Finset.range n₀, ‖T k f‖ / ρ k, fun n => ?_⟩
    have hsum : 0 ≤ ∑ k ∈ Finset.range n₀, ‖T k f‖ / ρ k :=
      Finset.sum_nonneg fun k _ => div_nonneg (norm_nonneg _) (hρ k).le
    rcases lt_or_ge n n₀ with hn | hn
    · have hterm : ‖T n f‖ / ρ n ≤ ∑ k ∈ Finset.range n₀, ‖T k f‖ / ρ k :=
        Finset.single_le_sum (f := fun k => ‖T k f‖ / ρ k)
          (fun k _ => div_nonneg (norm_nonneg _) (hρ k).le) (Finset.mem_range.mpr hn)
      have h1 : ‖T n f‖ = ‖T n f‖ / ρ n * ρ n := by field_simp [(hρ n).ne']
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (hρ n).le
      linarith [le_max_right M 0]
    · refine (hM n hn).trans (mul_le_mul_of_nonneg_right ?_ (hρ n).le)
      linarith [le_max_left M 0]
  · rintro ⟨M, hM⟩
    exact ⟨M, fun n _ => hM n⟩

end EventualRate

end RemizovProblem30Partial
