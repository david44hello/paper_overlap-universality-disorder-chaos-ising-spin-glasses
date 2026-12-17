-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassUniv.Defs.Couplings
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

/-!
# Lemma 2.5 (one-coordinate replacement)

Route: write `f(y) = f(0) + f'(0) y + f''(0) y^2 / 2 + r(y)`. Taylor's theorem (Lagrange form) gives
`|r(y)| ≤ M₂ y^2` and `|r(y)| ≤ M₃ |y|^3 / 6`. The first two moments of `aX` and `aZ` agree, so
`E f(aX) - E f(aZ) = E r(aX) - E r(aZ)`. The `X` term is split on `{|aX| > ε}`; the Gaussian term
uses `E|Z|^3 = 4 / √(2π) ≤ 2`, computed from the Gamma integral.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped Nat

namespace SpinGlassUniv

namespace OneCoordinate

/-- Taylor's theorem around `0` with the Lagrange remainder, stated with `iteratedDeriv`. -/
theorem taylor_lagrange_zero {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) (x : ℝ) :
    ∃ ξ : ℝ, f x - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f 0 / (k ! : ℝ) * x ^ k =
      iteratedDeriv (n + 1) f ξ * x ^ (n + 1) / ((n + 1)! : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨0, ?_⟩
    simp [Finset.sum_range_succ']
  · obtain ⟨ξ, -, hξ⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := 0) (x := x) hx.symm hf.contDiffOn
    refine ⟨ξ, ?_⟩
    rw [sub_zero] at hξ
    rw [← hξ, taylor_within_apply]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n + 1 := by
      have := Finset.mem_range.mp hk
      omega
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx.symm)
      ((hf.of_le (by exact_mod_cast hk')).contDiffAt) left_mem_uIcc]
    simp only [smul_eq_mul, sub_zero]
    ring

/-- The second-order Taylor remainder of `f` at `0`. -/
noncomputable def rem (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  f y - (f 0 + deriv f 0 * y + iteratedDeriv 2 f 0 / 2 * y ^ 2)

theorem continuous_rem {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) : Continuous (rem f) := by
  have := hf.continuous
  unfold rem
  fun_prop

/-- `|r(y)| ≤ M₃ |y|^3 / 6`. -/
theorem rem_bound_three {f : ℝ → ℝ} {M₃ : ℝ} (hf : ContDiff ℝ 3 f)
    (hf3 : ∀ y, |iteratedDeriv 3 f y| ≤ M₃) (y : ℝ) : |rem f y| ≤ M₃ * |y| ^ 3 / 6 := by
  have hf' : ContDiff ℝ ((2 : ℕ) + 1) f := by
    norm_num
    exact hf
  obtain ⟨ξ, hξ⟩ := taylor_lagrange_zero hf' y
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, iteratedDeriv_one,
    Nat.factorial] at hξ
  norm_num at hξ
  have hr : rem f y = iteratedDeriv 3 f ξ * y ^ 3 / 6 := by
    unfold rem
    linear_combination hξ
  rw [hr, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  gcongr
  exact hf3 ξ

/-- `|r(y)| ≤ M₂ y^2`. -/
theorem rem_bound_two {f : ℝ → ℝ} {M₂ : ℝ} (hf : ContDiff ℝ 3 f)
    (hf2 : ∀ y, |iteratedDeriv 2 f y| ≤ M₂) (y : ℝ) : |rem f y| ≤ M₂ * y ^ 2 := by
  have hf' : ContDiff ℝ ((1 : ℕ) + 1) f := hf.of_le (by norm_num)
  obtain ⟨ξ, hξ⟩ := taylor_lagrange_zero hf' y
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, iteratedDeriv_one,
    Nat.factorial] at hξ
  norm_num at hξ
  have hr : rem f y = (iteratedDeriv 2 f ξ - iteratedDeriv 2 f 0) / 2 * y ^ 2 := by
    unfold rem
    linear_combination hξ
  have h1 := abs_le.mp (hf2 ξ)
  have h2 := abs_le.mp (hf2 0)
  have hd : |iteratedDeriv 2 f ξ - iteratedDeriv 2 f 0| ≤ 2 * M₂ :=
    abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  rw [hr, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (sq_nonneg y)]
  calc |iteratedDeriv 2 f ξ - iteratedDeriv 2 f 0| / 2 * y ^ 2 ≤ 2 * M₂ / 2 * y ^ 2 := by
        gcongr
    _ = M₂ * y ^ 2 := by ring

/-- The pointwise split of `|r(a x)|` on `{|a x| > ε}` and its complement. -/
theorem rem_pointwise {f : ℝ → ℝ} {M₂ M₃ a ε : ℝ} (hf : ContDiff ℝ 3 f)
    (hf2 : ∀ y, |iteratedDeriv 2 f y| ≤ M₂) (hf3 : ∀ y, |iteratedDeriv 3 f y| ≤ M₃)
    (hε : 0 < ε) (x : ℝ) :
    |rem f (a * x)| ≤ M₂ * a ^ 2 * (if ε < |a * x| then x ^ 2 else 0)
      + M₃ / 6 * ε * a ^ 2 * x ^ 2 := by
  have hM₃ : 0 ≤ M₃ := (abs_nonneg _).trans (hf3 0)
  by_cases hx : ε < |a * x|
  · simp only [hx, ↓reduceIte]
    have h2 : |rem f (a * x)| ≤ M₂ * a ^ 2 * x ^ 2 := by
      calc |rem f (a * x)| ≤ M₂ * (a * x) ^ 2 := rem_bound_two hf hf2 _
        _ = M₂ * a ^ 2 * x ^ 2 := by ring
    have h3 : 0 ≤ M₃ / 6 * ε * a ^ 2 * x ^ 2 := by
      have : 0 ≤ M₃ / 6 * ε := mul_nonneg (div_nonneg hM₃ (by norm_num)) hε.le
      positivity
    linarith
  · simp only [hx, ↓reduceIte]
    replace hx : |a * x| ≤ ε := not_lt.mp hx
    calc |rem f (a * x)| ≤ M₃ * |a * x| ^ 3 / 6 := rem_bound_three hf hf3 _
      _ = M₃ / 6 * |a * x| * (a * x) ^ 2 := by
          rw [show |a * x| ^ 3 = |a * x| * |a * x| ^ 2 by ring, sq_abs]
          ring
      _ ≤ M₃ / 6 * ε * (a * x) ^ 2 := by
          have : 0 ≤ M₃ / 6 := div_nonneg hM₃ (by norm_num)
          gcongr
      _ = M₂ * a ^ 2 * 0 + M₃ / 6 * ε * a ^ 2 * x ^ 2 := by ring

/-- Moment matching: for `W` with mean zero and second moment one,
`E f(aW) = f(0) + f''(0) a^2 / 2 + E r(aW)`, and `r(aW)` is integrable. -/
theorem integral_comp_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {M₂ : ℝ} (hf : ContDiff ℝ 3 f)
    (hf2 : ∀ y, |iteratedDeriv 2 f y| ≤ M₂) (W : α → ℝ) (hW : MemLp W 2 μ)
    (hmean : ∫ ω, W ω ∂μ = 0) (hvar : ∫ ω, W ω ^ 2 ∂μ = 1) (a : ℝ) :
    Integrable (fun ω => rem f (a * W ω)) μ ∧
      ∫ ω, f (a * W ω) ∂μ = f 0 + iteratedDeriv 2 f 0 / 2 * a ^ 2 + ∫ ω, rem f (a * W ω) ∂μ := by
  have hW1 : Integrable W μ := hW.integrable one_le_two
  have hW2 : Integrable (fun ω => W ω ^ 2) μ := hW.integrable_sq
  have hmeas : AEStronglyMeasurable (fun ω => rem f (a * W ω)) μ :=
    (continuous_rem hf).comp_aestronglyMeasurable (hW.aestronglyMeasurable.const_mul a)
  have hint : Integrable (fun ω => rem f (a * W ω)) μ := by
    refine (hW2.const_mul (M₂ * a ^ 2)).mono' hmeas (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    calc |rem f (a * W ω)| ≤ M₂ * (a * W ω) ^ 2 := rem_bound_two hf hf2 _
      _ = M₂ * a ^ 2 * W ω ^ 2 := by ring
  refine ⟨hint, ?_⟩
  have i0 : Integrable (fun _ : α => f 0) μ := integrable_const _
  have i1 : Integrable (fun ω => deriv f 0 * a * W ω) μ := hW1.const_mul _
  have i2 : Integrable (fun ω => iteratedDeriv 2 f 0 / 2 * a ^ 2 * W ω ^ 2) μ := hW2.const_mul _
  have i01 : Integrable (fun ω => f 0 + deriv f 0 * a * W ω) μ := i0.add i1
  have i012 : Integrable
      (fun ω => f 0 + deriv f 0 * a * W ω + iteratedDeriv 2 f 0 / 2 * a ^ 2 * W ω ^ 2) μ :=
    i01.add i2
  calc ∫ ω, f (a * W ω) ∂μ
      = ∫ ω, ((f 0 + deriv f 0 * a * W ω) + iteratedDeriv 2 f 0 / 2 * a ^ 2 * W ω ^ 2)
          + rem f (a * W ω) ∂μ := by
        congr 1
        funext ω
        unfold rem
        ring
    _ = f 0 + iteratedDeriv 2 f 0 / 2 * a ^ 2 + ∫ ω, rem f (a * W ω) ∂μ := by
        rw [integral_add i012 hint, integral_add i01 i2,
          integral_add i0 i1, integral_const_mul, integral_const_mul, hmean, hvar]
        simp

/-- The third absolute moment of the standard Gaussian: `E|Z|^3 = 4 / √(2π) ≤ 2`. -/
theorem integral_abs_cube_gaussianReal_le :
    ∫ z, |z| ^ 3 ∂(gaussianReal 0 1) ≤ 2 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpt : ∀ x : ℝ, gaussianPDFReal 0 1 x • |x| ^ 3 =
      (√(2 * π))⁻¹ * (|x| ^ (3 : ℝ) * rexp (-(1 / 2) * |x| ^ (2 : ℝ))) := by
    intro x
    have h3 : |x| ^ (3 : ℝ) = |x| ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h2 : rexp (-(1 / 2) * |x| ^ (2 : ℝ)) = rexp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) := by
      congr 1
      rw [Real.rpow_two, sq_abs]
      push_cast
      ring
    rw [h3, h2, gaussianPDFReal, smul_eq_mul]
    simp only [NNReal.coe_one, mul_one]
    ring
  have hval : ∫ t in Ioi (0 : ℝ), t ^ (3 : ℝ) * rexp (-(1 / 2) * t ^ (2 : ℝ)) = 2 := by
    rw [integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num) (by norm_num)]
    rw [show (-((3 : ℝ) + 1) / 2) = -2 by norm_num, show ((3 : ℝ) + 1) / 2 = 2 by norm_num,
      Real.Gamma_two, Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  have hsqrt : (2 : ℝ) ≤ √(2 * π) := by
    calc (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √(2 * π) := Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
  calc ∫ x, gaussianPDFReal 0 1 x • |x| ^ 3
      = ∫ x, (fun t : ℝ => (√(2 * π))⁻¹ * (t ^ (3 : ℝ) * rexp (-(1 / 2) * t ^ (2 : ℝ)))) |x| := by
        congr 1
        funext x
        exact hpt x
    _ = 2 * ∫ t in Ioi (0 : ℝ), (√(2 * π))⁻¹ * (t ^ (3 : ℝ) * rexp (-(1 / 2) * t ^ (2 : ℝ))) :=
        integral_comp_abs
          (f := fun t : ℝ => (√(2 * π))⁻¹ * (t ^ (3 : ℝ) * rexp (-(1 / 2) * t ^ (2 : ℝ))))
    _ = 2 * ((√(2 * π))⁻¹ * 2) := by rw [integral_const_mul, hval]
    _ ≤ 2 := by
        have hpos : 0 < √(2 * π) := by positivity
        rw [show 2 * ((√(2 * π))⁻¹ * 2) = 4 / √(2 * π) by field_simp; ring]
        rw [div_le_iff₀ hpos]
        linarith

theorem integrable_abs_cube_gaussianReal :
    Integrable (fun z : ℝ => |z| ^ 3) (gaussianReal 0 1) := by
  have h3 : MemLp (id : ℝ → ℝ) ((3 : ℕ) : ENNReal) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ (by simp)
  simpa [Real.norm_eq_abs] using h3.integrable_norm_pow'

theorem memLp_two_gaussianReal : MemLp (fun z : ℝ => z) 2 (gaussianReal 0 1) :=
  memLp_id_gaussianReal' 2 (by norm_num)

theorem integral_sq_gaussianReal : ∫ z, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero measurable_id'.aemeasurable (by simp)] at h
  simpa using h

end OneCoordinate

open OneCoordinate in
/-- Lemma 2.5 (One-coordinate replacement). -/
theorem lemma_2_5_proof {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℝ → ℝ) (M₂ M₃ : ℝ) (hf : ContDiff ℝ 3 f)
    (hf2 : ∀ y, |iteratedDeriv 2 f y| ≤ M₂) (hf3 : ∀ y, |iteratedDeriv 3 f y| ≤ M₃)
    (X : Ω → ℝ) (hX : MemLp X 2 P) (hmean : ∫ ω, X ω ∂P = 0) (hvar : ∫ ω, X ω ^ 2 ∂P = 1)
    (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    |∫ ω, f (a * X ω) ∂P - ∫ z, f (a * z) ∂(gaussianReal 0 1)| ≤
      M₂ * a ^ 2 * ∫ ω, Set.indicator {ω | ε < |a * X ω|} (fun ω => X ω ^ 2) ω ∂P
        + M₃ / 6 * ε * a ^ 2 + M₃ / 3 * a ^ 3 := by
  have hM₃ : 0 ≤ M₃ := (abs_nonneg _).trans (hf3 0)
  obtain ⟨hintX, heqX⟩ := integral_comp_eq P hf hf2 X hX hmean hvar a
  obtain ⟨hintZ, heqZ⟩ := integral_comp_eq (gaussianReal 0 1) hf hf2 (fun z => z)
    memLp_two_gaussianReal (by simp) integral_sq_gaussianReal a
  -- the indicator term, as a function of `ω`
  have hind_eq : ∀ ω, Set.indicator {ω | ε < |a * X ω|} (fun ω => X ω ^ 2) ω
      = (fun y : ℝ => Set.indicator {y : ℝ | ε < |a * y|} (fun y => y ^ 2) y) (X ω) := by
    intro ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hg_meas : Measurable fun y : ℝ => Set.indicator {y : ℝ | ε < |a * y|} (fun y => y ^ 2) y :=
    (measurable_id.pow_const 2).indicator
      (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hind_meas : AEStronglyMeasurable
      (fun ω => Set.indicator {ω | ε < |a * X ω|} (fun ω => X ω ^ 2) ω) P := by
    have := (hg_meas.comp_aemeasurable hX.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    exact (hind_eq ω).symm
  have hind_int : Integrable
      (fun ω => Set.indicator {ω | ε < |a * X ω|} (fun ω => X ω ^ 2) ω) P := by
    refine hX.integrable_sq.mono' hind_meas (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs
    · rw [abs_of_nonneg (sq_nonneg _)]
    · simp [sq_nonneg]
  -- the `X` remainder
  have hRX : |∫ ω, rem f (a * X ω) ∂P| ≤
      M₂ * a ^ 2 * (∫ ω, Set.indicator {ω | ε < |a * X ω|} (fun ω => X ω ^ 2) ω ∂P)
        + M₃ / 6 * ε * a ^ 2 := by
    calc |∫ ω, rem f (a * X ω) ∂P| ≤ ∫ ω, |rem f (a * X ω)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (M₂ * a ^ 2 * Set.indicator {ω | ε < |a * X ω|} (fun ω => X ω ^ 2) ω
            + M₃ / 6 * ε * a ^ 2 * X ω ^ 2) ∂P := by
          refine integral_mono hintX.abs
            ((hind_int.const_mul _).add (hX.integrable_sq.const_mul _)) fun ω => ?_
          dsimp only
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
          exact rem_pointwise hf hf2 hf3 hε (X ω)
      _ = M₂ * a ^ 2 * (∫ ω, Set.indicator {ω | ε < |a * X ω|} (fun ω => X ω ^ 2) ω ∂P)
            + M₃ / 6 * ε * a ^ 2 := by
          rw [integral_add (hind_int.const_mul _) (hX.integrable_sq.const_mul _),
            integral_const_mul, integral_const_mul, hvar, mul_one]
  -- the Gaussian remainder
  have hRZ : |∫ z, rem f (a * z) ∂(gaussianReal 0 1)| ≤ M₃ / 3 * a ^ 3 := by
    have hc : 0 ≤ M₃ * a ^ 3 / 6 := div_nonneg (mul_nonneg hM₃ (pow_nonneg ha.le 3)) (by norm_num)
    calc |∫ z, rem f (a * z) ∂(gaussianReal 0 1)|
        ≤ ∫ z, |rem f (a * z)| ∂(gaussianReal 0 1) := abs_integral_le_integral_abs
      _ ≤ ∫ z, M₃ * a ^ 3 / 6 * |z| ^ 3 ∂(gaussianReal 0 1) := by
          refine integral_mono hintZ.abs (integrable_abs_cube_gaussianReal.const_mul _)
            fun z => ?_
          dsimp only
          calc |rem f (a * z)| ≤ M₃ * |a * z| ^ 3 / 6 := rem_bound_three hf hf3 _
            _ = M₃ * a ^ 3 / 6 * |z| ^ 3 := by
                rw [abs_mul, abs_of_pos ha]
                ring
      _ = M₃ * a ^ 3 / 6 * ∫ z, |z| ^ 3 ∂(gaussianReal 0 1) := integral_const_mul _ _
      _ ≤ M₃ * a ^ 3 / 6 * 2 :=
          mul_le_mul_of_nonneg_left integral_abs_cube_gaussianReal_le hc
      _ = M₃ / 3 * a ^ 3 := by ring
  rw [heqX, heqZ]
  have h1 := abs_le.mp hRX
  have h2 := abs_le.mp hRZ
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end SpinGlassUniv
