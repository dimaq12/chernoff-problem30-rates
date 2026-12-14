/-
# Superfast Chernoff convergence forces infinite-order tangency (unbounded generators)

Built on the frac-lap-lean `StronglyContinuousContractionSemigroup E` and on
`ChernoffProductNotes.ChernoffUnboundedRate` (Mathlib v4.36.0). Standard axioms only.

`S` is a `C₀` contraction semigroup with generator `L`; `IsGenStep S g g'` means `g ∈ D(L)`,
`L g = g'`. `F : ℝ≥0 → (E →L[ℝ] E)` is power bounded, `‖F(τ)ⁱ‖ ≤ M`.

Remizov (Problem 30 in Madou–Remizov–Vafadar, arXiv:2410.00416, Comments) expects that a Chernoff
function giving super fast convergence (faster than every power of `1/n`) satisfies
`F⁽ᵏ⁾(0) = Lᵏ` for every `k`. The bounded, operator-norm case is in `ChernoffExactRateOrderK`.
Here `L` is unbounded and convergence is strong, on vectors.

Main results:
* `norm_taylor_le` — Taylor's formula of every order on `D(Lᵐ⁺¹)`:
  `‖S(s) g − ∑_{i≤m} sⁱ/i! Lⁱ g‖ ≤ s^{m+1}/(m+1)! ‖L^{m+1} g‖`.
* `defect_sum_core` — discrete Duhamel with a defect of order `τ^{k+1}`:
  `‖Aⁿ f − S(nτ) f − n τ^{k+1} x‖ ≤ n (M δ + τ^{k+1} (M η + θ))`.
* `defect_norm_le_of_frequently_fast` — at a fixed `t > 0`, if `n^k ‖F(t/n)ⁿ f − S(t) f‖` is
  frequently small (that is, `liminf_n = 0`) and the one-step defect along the orbit is
  `τ^{k+1} q(s) + O(τ^{k+2})`, then `‖q(0)‖ ≤ M η + θ`. Here `η` is the oscillation of `q` on
  `[0, t]` and `θ` the small-time drift of `F(τ)ᵐ` on `q(0)` for `mτ ≤ t`.
* `defect_eq_zero_of_frequently_fast` — if this holds for `t` accumulating at `0`, then
  `q(0) = 0`.
* `superfast_forces_infinite_tangency`, `superfast_rate_forces_infinite_tangency` — **the main
  theorem.** Let `D` be dense, `S`-invariant, and consist of smooth vectors. Suppose `F` has on
  `D` a Taylor expansion of every order `F(τ) g = ∑_{i≤k} τⁱ/i! Jᵢ g + O(τ^{k+1})`, the remainder
  controlled by graph norms, with `J₀ = I` and `s ↦ Jᵢ S(s) g` Lipschitz at `0`. If the Chernoff
  products converge on `D` faster than every power of `1/n` (for `t` in a set accumulating at
  `0`), then `Jₖ g = Lᵏ g` for all `k` and all `g ∈ D`.
* `chernoff_exact_rate_order_k` — part (a), the exact order-`k` rate:
  `F(t/n)ⁿ f = S(t) f + (t/n)ᵏ ∫₀ᵗ S(t−s) q(s) ds + O(n^{−k−1})`, with an explicit constant.
* `norm_duhamel_integral_sub_le`, `duhamel_integral_ne_zero`, `exact_rate_lower_bound` —
  part (b): `‖∫₀ᵗ S(t−s) q(s) ds − t q(0)‖ ≤ (c₁ + ℓ) t²`, so `Bₖ(t) ≠ 0` for small `t` when
  `q(0) ≠ 0`, and `n^k ‖F(t/n)ⁿ f − S(t) f‖ ≥ tᵏ (t ‖q(0)‖ − (c₁+ℓ) t²) − R/n`.

The jets `Jᵢ` are Taylor coefficients (Peano form, remainder bounded by graph norms). They agree
with derivatives `F⁽ⁱ⁾(0) g` whenever `τ ↦ F(τ) g` is smooth at `0`. The statement is about the
asymptotic expansion, not about derivatives of a possibly non-smooth `F`.

References: P. R. Chernoff, J. Funct. Anal. 2 (1968) 238–242; K. R. Madou, I. D. Remizov,
R. Vafadar (eds.), arXiv:2410.00416, Problem 30.
-/
import ChernoffProductNotes.ChernoffUnboundedRate

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.longLine false

open scoped NNReal
open FracLap ChernoffProductNotes.ChernoffUnboundedRate

namespace ChernoffProductNotes.ChernoffSuperfastTangencyUnbounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-! ## 1. Generator chains and Taylor's formula of every order -/

/-- The generator is single valued. -/
theorem isGenStep_unique {S : StronglyContinuousContractionSemigroup E} {g a b : E}
    (ha : IsGenStep S g a) (hb : IsGenStep S g b) : a = b := by
  obtain ⟨hg, rfl⟩ := ha
  obtain ⟨hg', rfl⟩ := hb
  rfl

/-- **Taylor's formula of every order on `D(L^{m+1})`.** For a chain `g₀, g₁, …, g_{m+1}` with
`L gᵢ = gᵢ₊₁`, `‖S(s) g₀ − ∑_{i≤m} sⁱ/i! gᵢ‖ ≤ s^{m+1}/(m+1)! ‖g_{m+1}‖`. -/
theorem norm_taylor_le (S : StronglyContinuousContractionSemigroup E) :
    ∀ (m : ℕ) (g : ℕ → E), (∀ i ≤ m, IsGenStep S (g i) (g (i + 1))) → ∀ s : ℝ≥0,
      ‖S s (g 0) - ∑ i ∈ Finset.range (m + 1), ((s : ℝ) ^ i / (i.factorial : ℝ)) • g i‖
        ≤ (s : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) * ‖g (m + 1)‖ := by
  intro m
  induction m with
  | zero =>
    intro g hg s
    have h := (hg 0 le_rfl).norm_operator_sub_self_le s
    simpa using h
  | succ m ih =>
    intro g hg s
    have hg' : ∀ i ≤ m, IsGenStep S ((fun j => g (j + 1)) i) ((fun j => g (j + 1)) (i + 1)) :=
      fun i hi => hg (i + 1) (by omega)
    set P : ℝ → E := fun r =>
      ∑ i ∈ Finset.range (m + 1), (r ^ i / (i.factorial : ℝ)) • g (i + 1) with hP
    have hPc : Continuous P :=
      continuous_finsetSum _ fun i _ => ((continuous_pow i).div_const _).smul continuous_const
    have hII_S : IntervalIntegrable (fun r => S (Real.toNNReal r) (g 1))
        MeasureTheory.volume 0 (s : ℝ) :=
      (S.continuous_operator_toNNReal (g 1)).intervalIntegrable _ _
    have hintP : ∫ r in (0 : ℝ)..(s : ℝ), P r
        = ∑ i ∈ Finset.range (m + 1),
            ((s : ℝ) ^ (i + 1) / ((i + 1).factorial : ℝ)) • g (i + 1) := by
      simp only [hP]
      rw [intervalIntegral.integral_finsetSum
        (f := fun i r => (r ^ i / (i.factorial : ℝ)) • g (i + 1)) (fun i _ =>
        ((((continuous_pow i).div_const _).smul continuous_const).intervalIntegrable _ _))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_div, integral_pow]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      have : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
      field_simp
      ring
    have e0 : S s (g 0) - g 0 = ∫ r in (0 : ℝ)..(s : ℝ), S (Real.toNNReal r) (g 1) := by
      rw [(hg 0 (by omega)).operator_sub_self s, S.orbitIntegral_apply]
    have hrw : S s (g 0)
          - ∑ i ∈ Finset.range (m + 1 + 1), ((s : ℝ) ^ i / (i.factorial : ℝ)) • g i
        = ∫ r in (0 : ℝ)..(s : ℝ), (S (Real.toNNReal r) (g 1) - P r) := by
      rw [intervalIntegral.integral_sub hII_S (hPc.intervalIntegrable _ _), hintP, ← e0,
        Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
      abel
    rw [hrw]
    have hbound_pt : ∀ r ∈ Set.Ioc (0 : ℝ) (s : ℝ),
        ‖S (Real.toNNReal r) (g 1) - P r‖
          ≤ ‖g (m + 1 + 1)‖ / ((m + 1).factorial : ℝ) * r ^ (m + 1) := by
      intro r hr
      have h := ih (fun j => g (j + 1)) hg' (Real.toNNReal r)
      beta_reduce at h
      rw [Real.coe_toNNReal r hr.1.le] at h
      exact h.trans_eq (by ring)
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun r => S (Real.toNNReal r) (g 1) - P r)
      (g := fun r => ‖g (m + 1 + 1)‖ / ((m + 1).factorial : ℝ) * r ^ (m + 1))
      (a := 0) (b := (s : ℝ)) s.coe_nonneg
      (Filter.Eventually.of_forall hbound_pt)
      ((continuous_const.mul (continuous_pow _)).intervalIntegrable
        (μ := MeasureTheory.volume) _ _)
    have hcalc : ∫ r in (0 : ℝ)..(s : ℝ),
          ‖g (m + 1 + 1)‖ / ((m + 1).factorial : ℝ) * r ^ (m + 1)
        = (s : ℝ) ^ (m + 1 + 1) / ((m + 1 + 1).factorial : ℝ) * ‖g (m + 1 + 1)‖ := by
      rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ (m + 1)]
      push_cast
      have : ((m + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      field_simp
      ring
    rwa [hcalc] at hnorm_le

/-- Telescoping: `‖Aᵐ g − g‖ ≤ m M ‖A g − g‖` when `‖Aⁱ‖ ≤ M` for `i < m`. -/
theorem norm_pow_apply_sub_le (A : E →L[ℝ] E) (M : ℝ) (g : E) :
    ∀ m : ℕ, (∀ i < m, ‖A ^ i‖ ≤ M) → ‖(A ^ m) g - g‖ ≤ m * (M * ‖A g - g‖) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hpow
    have e : (A ^ (m + 1)) g - g = (A ^ m) (A g - g) + ((A ^ m) g - g) := by
      rw [pow_succ, ContinuousLinearMap.mul_apply, map_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have hM : 0 ≤ M := (norm_nonneg _).trans (hpow 0 (by omega))
    have h1 : ‖(A ^ m) (A g - g)‖ ≤ M * ‖A g - g‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hpow m (by omega)) (norm_nonneg _))
    have h2 := ih (fun i hi => hpow i (by omega))
    push_cast
    linarith

/-! ## 2. The discrete core: a defect of order `τ^{k+1}` -/

/-- **Discrete Duhamel with an order-`(k+1)` defect.** Suppose `‖Aⁱ‖ ≤ M` for `i < n`, the
one-step defect along the orbit is `τ^{k+1} qⱼ` up to `δ`, the `qⱼ` are `η`-close to `x`, and
`‖Aᵐ x − x‖ ≤ θ` for `m < n`. Then
`‖Aⁿ f − S(nτ) f − n τ^{k+1} x‖ ≤ n (M δ + τ^{k+1} (M η + θ))`. -/
theorem defect_sum_core (S : StronglyContinuousContractionSemigroup E) (A : E →L[ℝ] E)
    (τ : ℝ≥0) (n k : ℕ) (f x : E) (q : ℕ → E) (M δ η θ : ℝ)
    (hpow : ∀ i < n, ‖A ^ i‖ ≤ M)
    (hdef : ∀ j < n, ‖A (S (j • τ) f) - S τ (S (j • τ) f) - (τ : ℝ) ^ (k + 1) • q j‖ ≤ δ)
    (hq : ∀ j < n, ‖q j - x‖ ≤ η)
    (hx : ∀ m < n, ‖(A ^ m) x - x‖ ≤ θ) :
    ‖(A ^ n) f - S (n • τ) f - ((n : ℝ) * (τ : ℝ) ^ (k + 1)) • x‖
      ≤ n * (M * δ + (τ : ℝ) ^ (k + 1) * (M * η + θ)) := by
  set c : ℝ := (τ : ℝ) ^ (k + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hsum : ((n : ℝ) * c) • x = ∑ j ∈ Finset.range n, c • x := by
    rw [Finset.sum_const, Finset.card_range, mul_smul, Nat.cast_smul_eq_nsmul]
  rw [discrete_duhamel, hsum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range n,
      ‖(A ^ (n - 1 - j)) (A (S (j • τ) f) - S τ (S (j • τ) f)) - c • x‖
        ≤ M * δ + c * (M * η + θ) := by
    intro j hj
    have hj := Finset.mem_range.mp hj
    have hM : 0 ≤ M := (norm_nonneg _).trans (hpow 0 (by omega))
    have hP := hpow (n - 1 - j) (by omega)
    have e : (A ^ (n - 1 - j)) (A (S (j • τ) f) - S τ (S (j • τ) f)) - c • x
        = (A ^ (n - 1 - j)) (A (S (j • τ) f) - S τ (S (j • τ) f) - c • q j)
          + c • (A ^ (n - 1 - j)) (q j - x) + c • ((A ^ (n - 1 - j)) x - x) := by
      simp only [map_sub, map_smul, smul_sub]; abel
    rw [e]
    have h1 : ‖(A ^ (n - 1 - j)) (A (S (j • τ) f) - S τ (S (j • τ) f) - c • q j)‖ ≤ M * δ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hP (hdef j hj) (norm_nonneg _) hM)
    have h2 : ‖c • (A ^ (n - 1 - j)) (q j - x)‖ ≤ c * (M * η) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hP (hq j hj) (norm_nonneg _) hM)) hc0
    have h3 : ‖c • ((A ^ (n - 1 - j)) x - x)‖ ≤ c * θ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      exact mul_le_mul_of_nonneg_left (hx _ (by omega)) hc0
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ M * δ + c * (M * η) + c * θ := add_le_add (add_le_add h1 h2) h3
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## 3. Frequently fast convergence forces the leading defect to vanish -/

/-- **Fixed `t`.** Suppose `F` is power bounded and, along the orbit of `f`, the one-step defect
is `τ^{k+1} q(s)` up to `K τ^{k+2}` for `0 < τ ≤ τ₀`. Suppose also that `q` is `η`-close to `x` on
`[0, t]` and that `‖F(τ)ᵐ x − x‖ ≤ θ` whenever `mτ ≤ t`. If `n^k ‖F(t/n)ⁿ f − S(t) f‖` is
frequently arbitrarily small (`liminf = 0`), then `‖x‖ ≤ M η + θ`. -/
theorem defect_norm_le_of_frequently_fast (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → E →L[ℝ] E) (f x : E) (q : ℝ≥0 → E) (k : ℕ) (M K τ₀ η θ : ℝ) (t : ℝ≥0)
    (ht : 0 < t) (hτ₀ : 0 < τ₀)
    (hpow : ∀ (τ : ℝ≥0) (i : ℕ), ‖F τ ^ i‖ ≤ M)
    (hdef : ∀ τ : ℝ≥0, 0 < τ → (τ : ℝ) ≤ τ₀ → ∀ s : ℝ≥0,
      ‖F τ (S s f) - S τ (S s f) - (τ : ℝ) ^ (k + 1) • q s‖ ≤ K * (τ : ℝ) ^ (k + 2))
    (hq : ∀ s : ℝ≥0, s ≤ t → ‖q s - x‖ ≤ η)
    (hx : ∀ τ : ℝ≥0, 0 < τ → (τ : ℝ) ≤ τ₀ → ∀ m : ℕ, (m : ℝ) * τ ≤ t →
      ‖(F τ ^ m) x - x‖ ≤ θ)
    (hfast : ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
      (n : ℝ) ^ k * ‖(F (t / (n : ℝ≥0)) ^ n) f - S t f‖ ≤ ε) :
    ‖x‖ ≤ M * η + θ := by
  have hT : (0 : ℝ) < t := ht
  have key : ∀ n : ℕ, 0 < n → (t : ℝ) / n ≤ τ₀ →
      (t : ℝ) ^ (k + 1) * ‖x‖ ≤ (n : ℝ) ^ k * ‖(F (t / (n : ℝ≥0)) ^ n) f - S t f‖
        + |M * K| * (t : ℝ) ^ (k + 2) / n + (t : ℝ) ^ (k + 1) * (M * η + θ) := by
    intro n hn hτn
    set τ : ℝ≥0 := t / (n : ℝ≥0) with hτ
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hτR : (τ : ℝ) = (t : ℝ) / n := by rw [hτ, NNReal.coe_div, NNReal.coe_natCast]
    have hτpos : 0 < τ := div_pos ht (by exact_mod_cast hn)
    have hτ₀' : (τ : ℝ) ≤ τ₀ := hτR ▸ hτn
    have hnτ : n • τ = t := by
      apply NNReal.eq
      rw [NNReal.coe_nsmul, hτR, nsmul_eq_mul]
      field_simp
    have hjt : ∀ j < n, j • τ ≤ t := fun j hj => hnτ ▸ nsmul_le_nsmul_left zero_le hj.le
    have hcore := defect_sum_core S (F τ) τ n k f x (fun j => q (j • τ)) M
      (K * (τ : ℝ) ^ (k + 2)) η θ
      (fun i _ => hpow τ i)
      (fun j _ => hdef τ hτpos hτ₀' _)
      (fun j hj => hq _ (hjt j hj))
      (fun m hm => hx τ hτpos hτ₀' m (by
        rw [hτR]
        have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm.le
        calc (m : ℝ) * ((t : ℝ) / n) ≤ n * ((t : ℝ) / n) := by gcongr
          _ = (t : ℝ) := by field_simp))
    rw [hnτ] at hcore
    set e := (F τ ^ n) f - S t f with he
    have hineq : (n : ℝ) * (τ : ℝ) ^ (k + 1) * ‖x‖
        ≤ ‖e‖ + n * (M * (K * (τ : ℝ) ^ (k + 2)) + (τ : ℝ) ^ (k + 1) * (M * η + θ)) := by
      have h1 := norm_sub_le e (e - ((n : ℝ) * (τ : ℝ) ^ (k + 1)) • x)
      rw [sub_sub_cancel] at h1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
      linarith
    have hTn : (t : ℝ) = n * τ := by rw [hτR]; field_simp
    have hm := mul_le_mul_of_nonneg_left hineq (pow_nonneg hnR.le k)
    have eL : (n : ℝ) ^ k * ((n : ℝ) * (τ : ℝ) ^ (k + 1) * ‖x‖) = (n * (τ : ℝ)) ^ (k + 1) * ‖x‖ := by
      ring
    have eR : (n : ℝ) ^ k * (‖e‖ + n * (M * (K * (τ : ℝ) ^ (k + 2))
          + (τ : ℝ) ^ (k + 1) * (M * η + θ)))
        = (n : ℝ) ^ k * ‖e‖ + M * K * (n * (τ : ℝ)) ^ (k + 2) / n
          + (n * (τ : ℝ)) ^ (k + 1) * (M * η + θ) := by
      field_simp; ring
    rw [eL, eR] at hm
    have hMK : M * K * (n * (τ : ℝ)) ^ (k + 2) / n ≤ |M * K| * (n * (τ : ℝ)) ^ (k + 2) / n :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hnR.le
    rw [hTn]
    linarith
  have hpos : 0 < (t : ℝ) ^ (k + 1) := pow_pos hT _
  have hfinal : (t : ℝ) ^ (k + 1) * ‖x‖ ≤ (t : ℝ) ^ (k + 1) * (M * η + θ) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((t : ℝ) / τ₀)
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge (|M * K| * (t : ℝ) ^ (k + 2) / (ε / 2))
    obtain ⟨n, hn, hsmall⟩ := hfast (ε / 2) (by positivity) (max (max N₁ N₂) 1)
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN₁ : (N₁ : ℝ) ≤ n := by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hnN₂ : (N₂ : ℝ) ≤ n := by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    have hτn : (t : ℝ) / n ≤ τ₀ := by
      rw [div_le_iff₀ hnR]
      have := (div_le_iff₀ hτ₀).mp (hN₁.trans hnN₁)
      linarith
    have h := key n hn1 hτn
    have hR : |M * K| * (t : ℝ) ^ (k + 2) / n ≤ ε / 2 := by
      rw [div_le_iff₀ hnR]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp (hN₂.trans hnN₂)
      linarith
    linarith
  exact le_of_mul_le_mul_left hfinal hpos

/-- **Accumulating times.** Under the hypotheses of `defect_norm_le_of_frequently_fast` with
`‖q(s) − x‖ ≤ ℓ s` and small-time stability of `F(τ)ᵐ` on `x`, if the order-`k` frequently fast
convergence holds at times `t` accumulating at `0`, then the leading defect vanishes: `x = 0`. -/
theorem defect_eq_zero_of_frequently_fast (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → E →L[ℝ] E) (f x : E) (q : ℝ≥0 → E) (k : ℕ) (M K τ₀ ℓ : ℝ) (hτ₀ : 0 < τ₀)
    (hpow : ∀ (τ : ℝ≥0) (i : ℕ), ‖F τ ^ i‖ ≤ M)
    (hdef : ∀ τ : ℝ≥0, 0 < τ → (τ : ℝ) ≤ τ₀ → ∀ s : ℝ≥0,
      ‖F τ (S s f) - S τ (S s f) - (τ : ℝ) ^ (k + 1) • q s‖ ≤ K * (τ : ℝ) ^ (k + 2))
    (hq : ∀ s : ℝ≥0, ‖q s - x‖ ≤ ℓ * s)
    (hx : ∀ ε > 0, ∃ t₁ > 0, ∀ τ : ℝ≥0, 0 < τ → (τ : ℝ) ≤ τ₀ → ∀ m : ℕ,
      (m : ℝ) * τ ≤ t₁ → ‖(F τ ^ m) x - x‖ ≤ ε)
    (hfast : ∀ ε > 0, ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < ε ∧ ∀ ε' > 0, ∀ N : ℕ, ∃ n ≥ N,
      (n : ℝ) ^ k * ‖(F (t / (n : ℝ≥0)) ^ n) f - S t f‖ ≤ ε') :
    x = 0 := by
  by_contra hx0
  have ha : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hℓ : 0 ≤ ℓ := by
    have h1 := hq 1
    rw [NNReal.coe_one, mul_one] at h1
    exact (norm_nonneg _).trans h1
  have hM : 0 ≤ M := (norm_nonneg _).trans (hpow 0 0)
  have hd : 0 < 3 * (M * ℓ + 1) := by have := mul_nonneg hM hℓ; linarith
  obtain ⟨t₁, ht₁, hx₁⟩ := hx (‖x‖ / 3) (by positivity)
  have hεpos : 0 < min t₁ (‖x‖ / (3 * (M * ℓ + 1))) := lt_min ht₁ (div_pos ha hd)
  obtain ⟨t, ht, htε, hfast'⟩ := hfast _ hεpos
  have htt₁ : (t : ℝ) ≤ t₁ := htε.le.trans (min_le_left _ _)
  have h := defect_norm_le_of_frequently_fast S F f x q k M K τ₀ (ℓ * t) (‖x‖ / 3) t ht hτ₀
    hpow hdef
    (fun s hs => (hq s).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) hℓ))
    (fun τ h1 h2 m hm => hx₁ τ h1 h2 m (hm.trans htt₁)) hfast'
  have ht2 : (t : ℝ) < ‖x‖ / (3 * (M * ℓ + 1)) := htε.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ hd] at ht2
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  nlinarith [mul_nonneg hM hℓ]

/-! ## 4. Smooth vectors, jets, and the main theorem -/

/-- Iterates of the generator commute with the semigroup on an invariant set of smooth vectors. -/
theorem chain_operator_comm {S : StronglyContinuousContractionSemigroup E} {D : Set E}
    {Lp : ℕ → E → E} (hinv : ∀ s : ℝ≥0, ∀ g ∈ D, S s g ∈ D) (hL0 : ∀ g ∈ D, Lp 0 g = g)
    (hchain : ∀ g ∈ D, ∀ i, IsGenStep S (Lp i g) (Lp (i + 1) g)) {g : E} (hg : g ∈ D)
    (s : ℝ≥0) : ∀ i, Lp i (S s g) = S s (Lp i g) := by
  intro i
  induction i with
  | zero => rw [hL0 _ (hinv s g hg), hL0 g hg]
  | succ i ih =>
    have h1 := hchain _ (hinv s g hg) i
    have h2 := (hchain g hg i).operator s
    rw [ih] at h1
    exact isGenStep_unique h1 h2

/-- **Small-time stability from a dense first-order domain.** If `‖F(τ) g − g‖ ≤ C τ G(g)` on a
dense set `D` and `F` is power bounded, then for every `x`, `‖F(τ)ᵐ x − x‖ → 0` uniformly in
`mτ ≤ t₁` as `t₁ → 0`. -/
theorem small_time_stable_of_dense (F : ℝ≥0 → E →L[ℝ] E) (D : Set E) (G : E → ℝ)
    (M C τ₀ : ℝ) (hpow : ∀ (τ : ℝ≥0) (i : ℕ), ‖F τ ^ i‖ ≤ M) (hdense : Dense D)
    (h1 : ∀ g ∈ D, ∀ τ : ℝ≥0, 0 < τ → (τ : ℝ) ≤ τ₀ → ‖F τ g - g‖ ≤ C * τ * G g) (x : E) :
    ∀ ε > 0, ∃ t₁ > 0, ∀ τ : ℝ≥0, 0 < τ → (τ : ℝ) ≤ τ₀ → ∀ m : ℕ, (m : ℝ) * τ ≤ t₁ →
      ‖(F τ ^ m) x - x‖ ≤ ε := by
  intro ε hε
  have hM : 0 ≤ M := (norm_nonneg _).trans (hpow 0 0)
  have hM1 : 0 < 2 * (M + 1) := by linarith
  obtain ⟨g, hgD, hxg⟩ := hdense.exists_dist_lt x (div_pos hε hM1)
  set B := |C * G g| with hB
  have hu : 0 ≤ M * B := mul_nonneg hM (abs_nonneg _)
  have hne : 0 < 2 * (M * B + 1) := by linarith
  refine ⟨ε / (2 * (M * B + 1)), div_pos hε hne, fun τ hτ hτ₀' m hm => ?_⟩
  have hxg' : ‖x - g‖ * (2 * (M + 1)) < ε := by
    rw [← dist_eq_norm]; exact (lt_div_iff₀ hM1).mp hxg
  have hFg : ‖F τ g - g‖ ≤ B * τ := by
    refine (h1 g hgD τ hτ hτ₀').trans ?_
    calc C * τ * G g = (C * G g) * τ := by ring
      _ ≤ B * τ := mul_le_mul_of_nonneg_right (le_abs_self _) τ.coe_nonneg
  have hpowm := norm_pow_apply_sub_le (F τ) M g m (fun i _ => hpow τ i)
  have hm' : (m : ℝ) * (M * ‖F τ g - g‖) ≤ M * B * (ε / (2 * (M * B + 1))) := by
    calc (m : ℝ) * (M * ‖F τ g - g‖) ≤ m * (M * (B * τ)) := by gcongr
      _ = M * B * (m * τ) := by ring
      _ ≤ M * B * (ε / (2 * (M * B + 1))) := mul_le_mul_of_nonneg_left hm hu
  have hlast : M * B * (ε / (2 * (M * B + 1))) ≤ ε / 2 := by
    have key : M * B * (ε / (2 * (M * B + 1))) = (ε / 2) * (M * B / (M * B + 1)) := by
      field_simp
    rw [key]
    exact mul_le_of_le_one_right (by linarith) (div_le_one_of_le₀ (by linarith) (by linarith))
  have e : (F τ ^ m) x - x = (F τ ^ m) (x - g) + ((F τ ^ m) g - g) + (g - x) := by
    rw [map_sub]; abel
  have hA : ‖(F τ ^ m) (x - g)‖ ≤ M * ‖x - g‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hpow τ m) (norm_nonneg _))
  rw [e]
  have h3 := norm_add_le ((F τ ^ m) (x - g) + ((F τ ^ m) g - g)) (g - x)
  have h4 := norm_add_le ((F τ ^ m) (x - g)) ((F τ ^ m) g - g)
  rw [norm_sub_rev g x] at h3
  nlinarith

/-- **Main theorem: superfast convergence forces infinite-order tangency on `D`.**

Data:
* `D` is a dense `S`-invariant set of smooth vectors; `Lp i g = Lⁱ g` via generator chains.
* `J i` are the Taylor coefficients of `F` on `D`, with `J 0 = I`. For every order `k`,
  `‖F(τ) g − ∑_{i≤k} τⁱ/i! Jᵢ g‖ ≤ C τ^{k+1} ∑_{i≤m} ‖Lⁱ g‖` for `0 < τ ≤ τ₀`.
* Each jet is Lipschitz at `0` along orbits: `‖Jₖ S(s) g − Jₖ g‖ ≤ ℓ s`.

Hypothesis: for every `g ∈ D` and `k`, at times `t` accumulating at `0`, `n^k ‖F(t/n)ⁿ g − S(t) g‖`
is frequently arbitrarily small.

Conclusion: `Jₖ g = Lᵏ g` for all `k` and `g ∈ D`. -/
theorem superfast_forces_infinite_tangency (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → E →L[ℝ] E) (D : Set E) (Lp J : ℕ → E → E) (M τ₀ : ℝ) (hτ₀ : 0 < τ₀)
    (hpow : ∀ (τ : ℝ≥0) (i : ℕ), ‖F τ ^ i‖ ≤ M)
    (hinv : ∀ s : ℝ≥0, ∀ g ∈ D, S s g ∈ D) (hdense : Dense D)
    (hL0 : ∀ g ∈ D, Lp 0 g = g)
    (hchain : ∀ g ∈ D, ∀ i, IsGenStep S (Lp i g) (Lp (i + 1) g))
    (hJ0 : ∀ g ∈ D, J 0 g = g)
    (hjet : ∀ k : ℕ, ∃ (C : ℝ) (m : ℕ), ∀ g ∈ D, ∀ τ : ℝ≥0, 0 < τ → (τ : ℝ) ≤ τ₀ →
      ‖F τ g - ∑ i ∈ Finset.range (k + 1), ((τ : ℝ) ^ i / (i.factorial : ℝ)) • J i g‖
        ≤ C * (τ : ℝ) ^ (k + 1) * ∑ i ∈ Finset.range (m + 1), ‖Lp i g‖)
    (hJcont : ∀ k : ℕ, ∀ g ∈ D, ∃ ℓ : ℝ, ∀ s : ℝ≥0, ‖J k (S s g) - J k g‖ ≤ ℓ * s)
    (hfast : ∀ g ∈ D, ∀ k : ℕ, ∀ ε > 0, ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < ε ∧
      ∀ ε' > 0, ∀ N : ℕ, ∃ n ≥ N, (n : ℝ) ^ k * ‖(F (t / (n : ℝ≥0)) ^ n) g - S t g‖ ≤ ε') :
    ∀ k : ℕ, ∀ g ∈ D, J k g = Lp k g := by
  obtain ⟨C₀, m₀, hC₀⟩ := hjet 0
  have hstab : ∀ x : E, ∀ ε > 0, ∃ t₁ > 0, ∀ τ : ℝ≥0, 0 < τ → (τ : ℝ) ≤ τ₀ → ∀ m : ℕ,
      (m : ℝ) * τ ≤ t₁ → ‖(F τ ^ m) x - x‖ ≤ ε :=
    small_time_stable_of_dense F D (fun g => ∑ i ∈ Finset.range (m₀ + 1), ‖Lp i g‖) M C₀ τ₀
      hpow hdense (fun g hg τ h1 h2 => by
        have h := hC₀ g hg τ h1 h2
        simpa [hJ0 g hg] using h)
  have hall : ∀ k : ℕ, ∀ i ≤ k, ∀ g ∈ D, J i g = Lp i g := by
    intro k
    induction k with
    | zero =>
      intro i hi g hg
      obtain rfl : i = 0 := by omega
      rw [hJ0 g hg, hL0 g hg]
    | succ k ih =>
      intro i hi f hf
      rcases Nat.lt_or_ge i (k + 1) with h | h
      · exact ih i (by omega) f hf
      obtain rfl : i = k + 1 := by omega
      have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      set c : ℝ := 1 / ((k + 1).factorial : ℝ) with hc
      have hc0 : 0 < c := by positivity
      have hc1 : c ≤ 1 := by
        rw [hc, div_le_one hfac]
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
      set q : ℝ≥0 → E := fun s => c • (J (k + 1) (S s f) - Lp (k + 1) (S s f)) with hq
      set x : E := c • (J (k + 1) f - Lp (k + 1) f) with hx
      have hcomm := chain_operator_comm hinv hL0 hchain hf
      obtain ⟨C, m, hC⟩ := hjet (k + 1)
      obtain ⟨ℓ, hℓ⟩ := hJcont (k + 1) f hf
      set Gf := ∑ i ∈ Finset.range (m + 1), ‖Lp i f‖ with hGf
      have hx0 : x = 0 := by
        refine defect_eq_zero_of_frequently_fast S F f x q k M (|C| * Gf + ‖Lp (k + 2) f‖) τ₀
          (|ℓ| + ‖Lp (k + 2) f‖) hτ₀ hpow ?_ ?_ (hstab x) (hfast f hf k)
        · intro τ hτ hτ₀' s
          have hg : S s f ∈ D := hinv s f hf
          have hJsum : ∑ i ∈ Finset.range (k + 1 + 1),
                ((τ : ℝ) ^ i / (i.factorial : ℝ)) • J i (S s f)
              = ∑ i ∈ Finset.range (k + 1), ((τ : ℝ) ^ i / (i.factorial : ℝ)) • Lp i (S s f)
                + ((τ : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) • J (k + 1) (S s f) := by
            rw [Finset.sum_range_succ]
            congr 1
            exact Finset.sum_congr rfl fun i hi => by
              rw [ih i (by have := Finset.mem_range.mp hi; omega) _ hg]
          have hLsum : ∑ i ∈ Finset.range (k + 1 + 1),
                ((τ : ℝ) ^ i / (i.factorial : ℝ)) • Lp i (S s f)
              = ∑ i ∈ Finset.range (k + 1), ((τ : ℝ) ^ i / (i.factorial : ℝ)) • Lp i (S s f)
                + ((τ : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) • Lp (k + 1) (S s f) :=
            Finset.sum_range_succ _ _
          have htay0 := norm_taylor_le S (k + 1) (fun i => Lp i (S s f))
            (fun i _ => hchain _ hg i) τ
          beta_reduce at htay0
          rw [hL0 _ hg, hLsum] at htay0
          have htay : ‖S τ (S s f) - (∑ i ∈ Finset.range (k + 1),
                ((τ : ℝ) ^ i / (i.factorial : ℝ)) • Lp i (S s f)
                + ((τ : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) • Lp (k + 1) (S s f))‖
              ≤ (τ : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) * ‖Lp (k + 2) (S s f)‖ := htay0
          have hjetg0 := hC _ hg τ hτ hτ₀'
          rw [hJsum] at hjetg0
          have hjetg : ‖F τ (S s f) - (∑ i ∈ Finset.range (k + 1),
                ((τ : ℝ) ^ i / (i.factorial : ℝ)) • Lp i (S s f)
                + ((τ : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) • J (k + 1) (S s f))‖
              ≤ C * (τ : ℝ) ^ (k + 2) * ∑ i ∈ Finset.range (m + 1), ‖Lp i (S s f)‖ := hjetg0
          have hGg : ∑ i ∈ Finset.range (m + 1), ‖Lp i (S s f)‖ ≤ Gf :=
            Finset.sum_le_sum fun i _ => by rw [hcomm s i]; exact S.norm_apply_le _ _
          have hGg0 : 0 ≤ ∑ i ∈ Finset.range (m + 1), ‖Lp i (S s f)‖ :=
            Finset.sum_nonneg fun i _ => norm_nonneg _
          have hLk2 : ‖Lp (k + 2) (S s f)‖ ≤ ‖Lp (k + 2) f‖ := by
            rw [hcomm s]; exact S.norm_apply_le _ _
          have e : F τ (S s f) - S τ (S s f) - (τ : ℝ) ^ (k + 1) • q s
              = (F τ (S s f) - (∑ i ∈ Finset.range (k + 1),
                  ((τ : ℝ) ^ i / (i.factorial : ℝ)) • Lp i (S s f)
                  + ((τ : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) • J (k + 1) (S s f)))
                - (S τ (S s f) - (∑ i ∈ Finset.range (k + 1),
                  ((τ : ℝ) ^ i / (i.factorial : ℝ)) • Lp i (S s f)
                  + ((τ : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) • Lp (k + 1) (S s f))) := by
            have hqs : (τ : ℝ) ^ (k + 1) • q s
                = ((τ : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ))
                    • (J (k + 1) (S s f) - Lp (k + 1) (S s f)) := by
              simp only [hq, smul_smul, hc, mul_one_div]
            rw [hqs, smul_sub]
            abel
          have hX : (0 : ℝ) ≤ (τ : ℝ) ^ (k + 2) := by positivity
          have hfac2 : (1 : ℝ) ≤ ((k + 2).factorial : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
          rw [e]
          calc _ ≤ _ := norm_sub_le _ _
            _ ≤ C * (τ : ℝ) ^ (k + 2) * ∑ i ∈ Finset.range (m + 1), ‖Lp i (S s f)‖
                + (τ : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ) * ‖Lp (k + 2) (S s f)‖ :=
                add_le_add hjetg htay
            _ ≤ |C| * (τ : ℝ) ^ (k + 2) * Gf + (τ : ℝ) ^ (k + 2) * ‖Lp (k + 2) f‖ := by
                refine add_le_add ?_ ?_
                · calc C * (τ : ℝ) ^ (k + 2) * ∑ i ∈ Finset.range (m + 1), ‖Lp i (S s f)‖
                      ≤ |C| * (τ : ℝ) ^ (k + 2) * ∑ i ∈ Finset.range (m + 1), ‖Lp i (S s f)‖ :=
                        mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_right (le_abs_self C) hX) hGg0
                    _ ≤ |C| * (τ : ℝ) ^ (k + 2) * Gf :=
                        mul_le_mul_of_nonneg_left hGg (mul_nonneg (abs_nonneg _) hX)
                · exact mul_le_mul (div_le_self hX hfac2) hLk2 (norm_nonneg _) hX
            _ = (|C| * Gf + ‖Lp (k + 2) f‖) * (τ : ℝ) ^ (k + 2) := by ring
        · intro s
          have e : q s - x = c • ((J (k + 1) (S s f) - J (k + 1) f)
              - (S s (Lp (k + 1) f) - Lp (k + 1) f)) := by
            simp only [hq, hx, hcomm s (k + 1)]
            rw [← smul_sub]
            congr 1
            abel
          rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hc0]
          have h1 := hℓ s
          have h2 : ‖S s (Lp (k + 1) f) - Lp (k + 1) f‖ ≤ (s : ℝ) * ‖Lp (k + 2) f‖ :=
            (hchain f hf (k + 1)).norm_operator_sub_self_le s
          have h3 := norm_sub_le (J (k + 1) (S s f) - J (k + 1) f)
            (S s (Lp (k + 1) f) - Lp (k + 1) f)
          have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
          have h4 : ℓ * s ≤ |ℓ| * s := mul_le_mul_of_nonneg_right (le_abs_self ℓ) hs0
          have hv0 := norm_nonneg ((J (k + 1) (S s f) - J (k + 1) f)
            - (S s (Lp (k + 1) f) - Lp (k + 1) f))
          have h5 := mul_le_mul_of_nonneg_right hc1 hv0
          linarith
      have hcne : c ≠ 0 := hc0.ne'
      rw [hx, smul_eq_zero] at hx0
      rcases hx0 with h0 | h0
      · exact absurd h0 hcne
      · exact sub_eq_zero.mp h0
  exact fun k g hg => hall k k le_rfl g hg

/-- **Main theorem, rate form.** If for every `g ∈ D` and all small `t > 0` the products converge
faster than every power, `‖F(t/n)ⁿ g − S(t) g‖ ≤ C_k / n^k` for all `k`, then `Jₖ = Lᵏ` on `D`. -/
theorem superfast_rate_forces_infinite_tangency (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → E →L[ℝ] E) (D : Set E) (Lp J : ℕ → E → E) (M τ₀ : ℝ) (hτ₀ : 0 < τ₀)
    (hpow : ∀ (τ : ℝ≥0) (i : ℕ), ‖F τ ^ i‖ ≤ M)
    (hinv : ∀ s : ℝ≥0, ∀ g ∈ D, S s g ∈ D) (hdense : Dense D)
    (hL0 : ∀ g ∈ D, Lp 0 g = g)
    (hchain : ∀ g ∈ D, ∀ i, IsGenStep S (Lp i g) (Lp (i + 1) g))
    (hJ0 : ∀ g ∈ D, J 0 g = g)
    (hjet : ∀ k : ℕ, ∃ (C : ℝ) (m : ℕ), ∀ g ∈ D, ∀ τ : ℝ≥0, 0 < τ → (τ : ℝ) ≤ τ₀ →
      ‖F τ g - ∑ i ∈ Finset.range (k + 1), ((τ : ℝ) ^ i / (i.factorial : ℝ)) • J i g‖
        ≤ C * (τ : ℝ) ^ (k + 1) * ∑ i ∈ Finset.range (m + 1), ‖Lp i g‖)
    (hJcont : ∀ k : ℕ, ∀ g ∈ D, ∃ ℓ : ℝ, ∀ s : ℝ≥0, ‖J k (S s g) - J k g‖ ≤ ℓ * s)
    (hrate : ∀ g ∈ D, ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ t₀ → ∀ k : ℕ,
      ∃ Ck : ℝ, ∀ n : ℕ, 0 < n → ‖(F (t / (n : ℝ≥0)) ^ n) g - S t g‖ ≤ Ck / (n : ℝ) ^ k) :
    ∀ k : ℕ, ∀ g ∈ D, J k g = Lp k g := by
  refine superfast_forces_infinite_tangency S F D Lp J M τ₀ hτ₀ hpow hinv hdense hL0 hchain hJ0
    hjet hJcont ?_
  intro g hg k ε hε
  obtain ⟨t₀, ht₀, hr⟩ := hrate g hg
  set t : ℝ≥0 := ⟨min t₀ (ε / 2), le_min ht₀.le (by positivity)⟩ with htdef
  have htR : (t : ℝ) = min t₀ (ε / 2) := rfl
  have htpos : 0 < t := by
    rw [← NNReal.coe_pos, htR]; exact lt_min ht₀ (by positivity)
  refine ⟨t, htpos, ?_, ?_⟩
  · rw [htR]; exact (min_le_right _ _).trans_lt (by linarith)
  intro ε' hε' N
  obtain ⟨Ck, hCk⟩ := hr t htpos (by rw [htR]; exact min_le_left _ _) (k + 1)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (|Ck| / ε')
  refine ⟨max (max N N₂) 1, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  set n := max (max N N₂) 1 with hn
  have hn1 : 1 ≤ n := le_max_right _ _
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnN₂ : (N₂ : ℝ) ≤ n := by
    exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
  have hb := mul_le_mul_of_nonneg_left (hCk n hn1) (pow_nonneg hnR.le k)
  have e : (n : ℝ) ^ k * (Ck / (n : ℝ) ^ (k + 1)) = Ck / n := by field_simp; ring
  rw [e] at hb
  have h2 : Ck / n ≤ ε' := by
    rw [div_le_iff₀ hnR]
    have := (div_le_iff₀ hε').mp (hN₂.trans hnN₂)
    linarith [le_abs_self Ck]
  linarith

/-! ## 5. Part (a): the exact order-`k` rate with a Duhamel integral -/

/-- **Exact order-`k` rate (`k ≥ 1`), path version.** Suppose
* `‖F(τ)ʲ‖ ≤ M`;
* second-order consistency `‖F(τ) g − S(τ) g‖ ≤ K τ² ‖L² g‖` on `D(L²)` for `τ ≤ τ₀`;
* along the orbit of `f`, the one-step defect is `τ^{k+1} q(s)` up to `K_d τ^{k+2}`;
* on `[0, t]` the path `q` is `ℓ`-Lipschitz, with `q(s) ∈ D(L²)`, `‖L q(s)‖ ≤ c₁` and
  `‖L² q(s)‖ ≤ c₂`.

Then, with `τ = t/n ≤ τ₀`,
`‖F(t/n)ⁿ f − S(t) f − (tᵏ/nᵏ) ∫₀ᵗ S(t−s) q(s) ds‖
   ≤ (M K_d t^{k+2} + M K c₂ t^{k+3} + t^{k+2} (c₁ + ℓ)) / n^{k+1}`.
For `q(s) = E S(s) f` this is `F(t/n)ⁿ f − S(t) f = n^{−k} Bₖ(t) f + O(n^{−k−1})`. -/
theorem chernoff_exact_rate_order_k (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → E →L[ℝ] E) (q : ℝ≥0 → E) (M K Kd c₁ c₂ ℓ τ₀ : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hK : 0 ≤ K) (hc₁ : 0 ≤ c₁) (hℓ : 0 ≤ ℓ)
    (hpow : ∀ (τ : ℝ≥0) (j : ℕ), ‖F τ ^ j‖ ≤ M)
    (hcons : ∀ τ : ℝ≥0, (τ : ℝ) ≤ τ₀ → ∀ g g₁ g₂ : E, IsGenStep S g g₁ → IsGenStep S g₁ g₂ →
      ‖F τ g - S τ g‖ ≤ K * (τ : ℝ) ^ 2 * ‖g₂‖)
    (t : ℝ≥0) {n : ℕ} (hn : 0 < n) (htn : (t : ℝ) / n ≤ τ₀) (f : E)
    (hdef : ∀ τ : ℝ≥0, (τ : ℝ) ≤ τ₀ → ∀ s ≤ t,
      ‖F τ (S s f) - S τ (S s f) - (τ : ℝ) ^ (k + 1) • q s‖ ≤ Kd * (τ : ℝ) ^ (k + 2))
    (hq : ∀ s ≤ t, ∃ u₁ u₂ : E, IsGenStep S (q s) u₁ ∧ IsGenStep S u₁ u₂ ∧
      ‖u₁‖ ≤ c₁ ∧ ‖u₂‖ ≤ c₂)
    (hlip : ∀ a ≤ t, ∀ b ≤ t, ‖q a - q b‖ ≤ ℓ * |(a : ℝ) - b|) :
    ‖(F (t / (n : ℝ≥0)) ^ n) f - S t f - ((t : ℝ) ^ k / (n : ℝ) ^ k) •
        ∫ s in (0 : ℝ)..(t : ℝ), S (Real.toNNReal ((t : ℝ) - s)) (q (Real.toNNReal s))‖
      ≤ (M * Kd * (t : ℝ) ^ (k + 2) + M * K * c₂ * (t : ℝ) ^ (k + 3)
          + (t : ℝ) ^ (k + 2) * (c₁ + ℓ)) / (n : ℝ) ^ (k + 1) := by
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  set τ : ℝ≥0 := t / (n : ℝ≥0) with hτ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hτR : (τ : ℝ) = (t : ℝ) / n := by rw [hτ, NNReal.coe_div, NNReal.coe_natCast]
  have hτ₀' : (τ : ℝ) ≤ τ₀ := hτR ▸ htn
  have hnτ : n • τ = t := by
    apply NNReal.eq
    rw [NNReal.coe_nsmul, hτR, nsmul_eq_mul]
    field_simp
  have hM : 0 ≤ M := (norm_nonneg _).trans (hpow 0 0)
  have hτ0 : (0 : ℝ) ≤ τ := τ.coe_nonneg
  have hkt : ∀ j < n, j • τ ≤ t := fun j hj => hnτ ▸ nsmul_le_nsmul_left zero_le hj.le
  have h := chernoff_leading_term_integral S (F τ) τ n f (fun s => (τ : ℝ) ^ p • q s) M
    (Kd * (τ : ℝ) ^ (p + 1 + 2)) (M * K * n * (τ : ℝ) ^ 2 * ((τ : ℝ) ^ p * c₂))
    ((τ : ℝ) ^ p * c₁) ((τ : ℝ) ^ p * ℓ) (by positivity) (by positivity)
    (fun j _ => hpow τ j)
    (fun j hj => by
      have h0 := hdef τ hτ₀' (j • τ) (hkt j hj)
      rw [smul_smul, ← pow_add, show 2 + p = p + 1 + 1 by omega]
      exact h0)
    (fun j hj => by
      obtain ⟨u₁, u₂, hu₁, hu₂, -, hu₂'⟩ := hq (j • τ) (hkt j hj)
      refine (chernoff_rate_unbounded S (F τ) τ (n - 1 - j) M K hK (fun i _ => hpow τ i)
        (hcons τ hτ₀') (hu₁.smul ((τ : ℝ) ^ p)) (hu₂.smul ((τ : ℝ) ^ p))).trans ?_
      have hm : ((n - 1 - j : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - 1 - j ≤ n)
      have hMK : 0 ≤ M * K := mul_nonneg hM hK
      have hτp : (0 : ℝ) ≤ (τ : ℝ) ^ p := by positivity
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτp]
      calc M * K * ((n - 1 - j : ℕ) : ℝ) * (τ : ℝ) ^ 2 * ((τ : ℝ) ^ p * ‖u₂‖)
          = (M * K * (τ : ℝ) ^ 2) * (((n - 1 - j : ℕ) : ℝ) * ((τ : ℝ) ^ p * ‖u₂‖)) := by ring
        _ ≤ (M * K * (τ : ℝ) ^ 2) * (n * ((τ : ℝ) ^ p * c₂)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hm (mul_le_mul_of_nonneg_left hu₂' hτp)
              (by positivity) hnR.le
        _ = M * K * n * (τ : ℝ) ^ 2 * ((τ : ℝ) ^ p * c₂) := by ring)
    (fun s hs => by
      rw [hnτ] at hs
      obtain ⟨u₁, u₂, hu₁, -, hu₁', -⟩ := hq s hs
      refine ⟨(τ : ℝ) ^ p • u₁, hu₁.smul _, ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hu₁' (by positivity))
    (fun a ha b hb => by
      rw [hnτ] at ha hb
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlip a ha b hb) (by positivity))
  rw [hnτ] at h
  have hI : ∫ s in (0 : ℝ)..(t : ℝ),
        S (Real.toNNReal ((t : ℝ) - s)) ((τ : ℝ) ^ p • q (Real.toNNReal s))
      = (τ : ℝ) ^ p • ∫ s in (0 : ℝ)..(t : ℝ),
          S (Real.toNNReal ((t : ℝ) - s)) (q (Real.toNNReal s)) := by
    simp_rw [map_smul]
    exact intervalIntegral.integral_smul _ _
  rw [hI, smul_smul] at h
  have hcoef : (τ : ℝ) * (τ : ℝ) ^ p = (t : ℝ) ^ (p + 1) / (n : ℝ) ^ (p + 1) := by
    rw [hτR, ← pow_succ', div_pow]
  rw [hcoef] at h
  refine h.trans (le_of_eq ?_)
  have htτ : (t : ℝ) = n * τ := by rw [hτR]; field_simp
  rw [htτ, eq_div_iff (by positivity)]
  ring

/-! ## 6. Part (b): the leading coefficient does not vanish for small `t` -/

/-- **Small-time behaviour of the Duhamel integral.** If on `[0, t]` the path `q` is
`ℓ`-Lipschitz and `‖L q(s)‖ ≤ c₁`, then `‖∫₀ᵗ S(t−s) q(s) ds − t q(0)‖ ≤ (c₁ + ℓ) t²`.
Hence `t⁻¹ ∫₀ᵗ S(t−s) q(s) ds → q(0)`. -/
theorem norm_duhamel_integral_sub_le (S : StronglyContinuousContractionSemigroup E)
    (q : ℝ≥0 → E) (t : ℝ≥0) (c₁ ℓ : ℝ) (hc₁ : 0 ≤ c₁) (hℓ : 0 ≤ ℓ)
    (hgen : ∀ s ≤ t, ∃ u, IsGenStep S (q s) u ∧ ‖u‖ ≤ c₁)
    (hlip : ∀ a ≤ t, ∀ b ≤ t, ‖q a - q b‖ ≤ ℓ * |(a : ℝ) - b|) :
    ‖(∫ s in (0 : ℝ)..(t : ℝ), S (Real.toNNReal ((t : ℝ) - s)) (q (Real.toNNReal s)))
        - (t : ℝ) • q 0‖ ≤ (c₁ + ℓ) * (t : ℝ) ^ 2 := by
  set φ : ℝ → E := fun s => S (Real.toNNReal ((t : ℝ) - s)) (q (Real.toNNReal s)) with hφ
  have hlipφ : ∀ x ∈ Set.Icc (0 : ℝ) t, ∀ y ∈ Set.Icc (0 : ℝ) t,
      dist (φ x) (φ y) ≤ (c₁ + ℓ) * dist x y := by
    intro x hx y hy
    rw [dist_eq_norm, Real.dist_eq]
    have hxT : Real.toNNReal x ≤ t := Real.toNNReal_le_iff_le_coe.mpr hx.2
    have hyT : Real.toNNReal y ≤ t := Real.toNNReal_le_iff_le_coe.mpr hy.2
    refine (norm_operator_apply_sub_le S q t c₁ ℓ hgen hlip hxT hyT).trans (le_of_eq ?_)
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hx.2), Real.coe_toNNReal _ (sub_nonneg.mpr hy.2),
      Real.coe_toNNReal _ hx.1, Real.coe_toNNReal _ hy.1,
      show (t : ℝ) - x - (t - y) = -(x - y) by ring, abs_neg]
    ring
  have hcont : ContinuousOn φ (Set.Icc 0 t) :=
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (c₁ + ℓ)) (fun x hx y hy => by
      rw [Real.coe_toNNReal _ (by positivity)]; exact hlipφ x hx y hy)).continuousOn
  have hint : IntervalIntegrable φ MeasureTheory.volume 0 (t : ℝ) :=
    hcont.intervalIntegrable_of_Icc t.coe_nonneg
  have e : (∫ s in (0 : ℝ)..(t : ℝ), φ s) - (t : ℝ) • q 0
      = ∫ s in (0 : ℝ)..(t : ℝ), (φ s - q 0) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero]
  rw [e]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ))
    (C := (c₁ + ℓ) * t) (f := fun s => φ s - q 0) (fun s hs => by
      rw [Set.uIoc_of_le t.coe_nonneg] at hs
      have hs' : s ∈ Set.Icc (0 : ℝ) t := ⟨hs.1.le, hs.2⟩
      have hsT : Real.toNNReal s ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs'.2
      have h := norm_operator_apply_sub_le S q t c₁ ℓ hgen hlip
        (a := Real.toNNReal ((t : ℝ) - s)) (a' := 0) hsT zero_le
      rw [S.zero_apply, Real.coe_toNNReal _ (sub_nonneg.mpr hs'.2),
        Real.coe_toNNReal _ hs'.1, NNReal.coe_zero, sub_zero, sub_zero,
        abs_of_nonneg (sub_nonneg.mpr hs'.2), abs_of_nonneg hs'.1] at h
      refine h.trans ?_
      nlinarith [hs'.1, hs'.2])
  refine hb.trans (le_of_eq ?_)
  rw [sub_zero, abs_of_nonneg t.coe_nonneg]
  ring

/-- **Nonvanishing of the leading coefficient.** If `(c₁ + ℓ) t < ‖q(0)‖` and `t > 0`, then
`∫₀ᵗ S(t−s) q(s) ds ≠ 0`; in particular `Bₖ(t) = tᵏ ∫₀ᵗ S(t−s) q(s) ds ≠ 0`. -/
theorem duhamel_integral_ne_zero (S : StronglyContinuousContractionSemigroup E)
    (q : ℝ≥0 → E) (t : ℝ≥0) (c₁ ℓ : ℝ) (hc₁ : 0 ≤ c₁) (hℓ : 0 ≤ ℓ)
    (hgen : ∀ s ≤ t, ∃ u, IsGenStep S (q s) u ∧ ‖u‖ ≤ c₁)
    (hlip : ∀ a ≤ t, ∀ b ≤ t, ‖q a - q b‖ ≤ ℓ * |(a : ℝ) - b|)
    (ht : 0 < t) (hsmall : (c₁ + ℓ) * t < ‖q 0‖) :
    (∫ s in (0 : ℝ)..(t : ℝ), S (Real.toNNReal ((t : ℝ) - s)) (q (Real.toNNReal s))) ≠ 0 := by
  intro h0
  have h := norm_duhamel_integral_sub_le S q t c₁ ℓ hc₁ hℓ hgen hlip
  rw [h0, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.coe_nonneg] at h
  have htR : (0 : ℝ) < t := ht
  nlinarith

/-- **Exact rate, lower bound.** Under the hypotheses of `chernoff_exact_rate_order_k`,
`n^k ‖F(t/n)ⁿ f − S(t) f‖ ≥ tᵏ (t ‖q(0)‖ − (c₁+ℓ) t²) − R/n` with
`R = M K_d t^{k+2} + M K c₂ t^{k+3} + t^{k+2} (c₁+ℓ)`. So the order `n^{−k}` is attained exactly
when `q(0) ≠ 0` and `t < ‖q(0)‖/(c₁+ℓ)`. -/
theorem exact_rate_lower_bound (S : StronglyContinuousContractionSemigroup E)
    (F : ℝ≥0 → E →L[ℝ] E) (q : ℝ≥0 → E) (M K Kd c₁ c₂ ℓ τ₀ : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hK : 0 ≤ K) (hc₁ : 0 ≤ c₁) (hℓ : 0 ≤ ℓ)
    (hpow : ∀ (τ : ℝ≥0) (j : ℕ), ‖F τ ^ j‖ ≤ M)
    (hcons : ∀ τ : ℝ≥0, (τ : ℝ) ≤ τ₀ → ∀ g g₁ g₂ : E, IsGenStep S g g₁ → IsGenStep S g₁ g₂ →
      ‖F τ g - S τ g‖ ≤ K * (τ : ℝ) ^ 2 * ‖g₂‖)
    (t : ℝ≥0) {n : ℕ} (hn : 0 < n) (htn : (t : ℝ) / n ≤ τ₀) (f : E)
    (hdef : ∀ τ : ℝ≥0, (τ : ℝ) ≤ τ₀ → ∀ s ≤ t,
      ‖F τ (S s f) - S τ (S s f) - (τ : ℝ) ^ (k + 1) • q s‖ ≤ Kd * (τ : ℝ) ^ (k + 2))
    (hq : ∀ s ≤ t, ∃ u₁ u₂ : E, IsGenStep S (q s) u₁ ∧ IsGenStep S u₁ u₂ ∧
      ‖u₁‖ ≤ c₁ ∧ ‖u₂‖ ≤ c₂)
    (hlip : ∀ a ≤ t, ∀ b ≤ t, ‖q a - q b‖ ≤ ℓ * |(a : ℝ) - b|) :
    (t : ℝ) ^ k * ((t : ℝ) * ‖q 0‖ - (c₁ + ℓ) * (t : ℝ) ^ 2)
        - (M * Kd * (t : ℝ) ^ (k + 2) + M * K * c₂ * (t : ℝ) ^ (k + 3)
          + (t : ℝ) ^ (k + 2) * (c₁ + ℓ)) / n
      ≤ (n : ℝ) ^ k * ‖(F (t / (n : ℝ≥0)) ^ n) f - S t f‖ := by
  have hA := chernoff_exact_rate_order_k S F q M K Kd c₁ c₂ ℓ τ₀ k hk hK hc₁ hℓ hpow hcons t hn
    htn f hdef hq hlip
  have hB := norm_duhamel_integral_sub_le S q t c₁ ℓ hc₁ hℓ
    (fun s hs => by obtain ⟨u₁, u₂, hu₁, -, hu₁', -⟩ := hq s hs; exact ⟨u₁, hu₁, hu₁'⟩) hlip
  set I := ∫ s in (0 : ℝ)..(t : ℝ), S (Real.toNNReal ((t : ℝ) - s)) (q (Real.toNNReal s))
  set e := (F (t / (n : ℝ≥0)) ^ n) f - S t f
  set R := M * Kd * (t : ℝ) ^ (k + 2) + M * K * c₂ * (t : ℝ) ^ (k + 3)
    + (t : ℝ) ^ (k + 2) * (c₁ + ℓ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  -- `‖I‖ ≥ t ‖q 0‖ − (c₁+ℓ) t²`
  have hI : (t : ℝ) * ‖q 0‖ - (c₁ + ℓ) * (t : ℝ) ^ 2 ≤ ‖I‖ := by
    have h1 := norm_sub_le I (I - (t : ℝ) • q 0)
    rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at h1
    linarith
  -- `‖(tᵏ/nᵏ) I‖ ≤ ‖e‖ + R/n^{k+1}`
  have hc : 0 ≤ (t : ℝ) ^ k / (n : ℝ) ^ k := by positivity
  have hE : (t : ℝ) ^ k / (n : ℝ) ^ k * ‖I‖ ≤ ‖e‖ + R / (n : ℝ) ^ (k + 1) := by
    have h1 := norm_sub_le e (e - ((t : ℝ) ^ k / (n : ℝ) ^ k) • I)
    rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc] at h1
    linarith
  have hm := mul_le_mul_of_nonneg_left hE (pow_nonneg hnR.le k)
  have eL : (n : ℝ) ^ k * ((t : ℝ) ^ k / (n : ℝ) ^ k * ‖I‖) = (t : ℝ) ^ k * ‖I‖ := by
    field_simp
  have eR : (n : ℝ) ^ k * (‖e‖ + R / (n : ℝ) ^ (k + 1)) = (n : ℝ) ^ k * ‖e‖ + R / n := by
    field_simp; ring
  rw [eL, eR] at hm
  have := mul_le_mul_of_nonneg_left hI (pow_nonneg ht0 k)
  linarith

end ChernoffProductNotes.ChernoffSuperfastTangencyUnbounded
