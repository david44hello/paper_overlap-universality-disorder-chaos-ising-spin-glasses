-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Increasing the scale of a centered random variable

Apply the supporting-slope inequality both to a convex test and to its
quadratic complement. The resulting pointwise bounds control the change
in expectation without differentiating under the integral.
-/

open MeasureTheory

namespace SpinGlassUniv

private lemma initial_slope {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (h₂ : ∀ t, 0 ≤ iteratedDeriv 2 f t) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    deriv f 0 * (b - a) ≤ f b - f a := by
  have hd := hf.differentiable (by norm_num)
  have hmono : Monotone (deriv f) := by
    apply monotone_of_deriv_nonneg hf.differentiable_deriv_two
    intro t
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h₂ t
  exact (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
    hd.continuous.continuousOn hd.differentiableOn (fun _ ht => hmono (interior_subset ht))
    a ha b (ha.trans hab) hab

private lemma bounded_curvature {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ 2 f)
    (h₂ : ∀ t, 0 ≤ iteratedDeriv 2 f t ∧ iteratedDeriv 2 f t ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ f b - f a - deriv f 0 * (b - a) ∧
    f b - f a - deriv f 0 * (b - a) ≤ M / 2 * (b ^ 2 - a ^ 2) := by
  refine ⟨sub_nonneg.mpr (initial_slope hf (fun t => (h₂ t).1) ha hab), ?_⟩
  let g (t : ℝ) := M / 2 * t ^ 2 - f t
  have hg : ContDiff ℝ 2 g := by unfold g; fun_prop
  have hg' : deriv g = fun t => M * t - deriv f t := by
    funext t
    have hder := ((hf.differentiable (by norm_num)) t).hasDerivAt
    have hq := (((hasDerivAt_id' t).pow 2).const_mul (M / 2)).sub hder
    exact hq.deriv.trans (by ring)
  have hg₂ (t : ℝ) : 0 ≤ iteratedDeriv 2 g t := by
    have hder := (hf.differentiable_deriv_two t).hasDerivAt
    have hq := ((hasDerivAt_id' t).const_mul M).sub hder
    have ht := (h₂ t).2
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, hg'] at ht ⊢
    change 0 ≤ deriv ((fun y => M * y) - deriv f) t
    rw [hq.deriv, mul_one]
    exact sub_nonneg.mpr ht
  have hupper := initial_slope hg hg₂ ha hab
  rw [hg'] at hupper
  unfold g at hupper
  linarith only [hupper]

private lemma centered_increment {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ 2 f)
    (h₂ : ∀ t, 0 ≤ iteratedDeriv 2 f t ∧ iteratedDeriv 2 f t ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : ℝ) :
    0 ≤ f (b * x) - f (a * x) - (deriv f 0 * (b - a)) * x ∧
    f (b * x) - f (a * x) - (deriv f 0 * (b - a)) * x ≤
      M / 2 * (b ^ 2 - a ^ 2) * x ^ 2 := by
  let g (t : ℝ) := f (x * t)
  have hg : ContDiff ℝ 2 g := hf.comp (by fun_prop : ContDiff ℝ 2 (fun t => x * t))
  have hg₂ (t : ℝ) : 0 ≤ iteratedDeriv 2 g t ∧ iteratedDeriv 2 g t ≤ x ^ 2 * M := by
    unfold g
    rw [iteratedDeriv_comp_const_mul hf]
    exact ⟨mul_nonneg (sq_nonneg _) (h₂ _).1,
      mul_le_mul_of_nonneg_left (h₂ _).2 (sq_nonneg x)⟩
  have h := bounded_curvature hg hg₂ ha hab
  unfold g at h
  rw [deriv_comp_mul_left, mul_zero, smul_eq_mul, mul_comm x b, mul_comm x a] at h
  constructor <;> linarith only [h.1, h.2]

/-- The gain in expectation when increasing the scale from `a` to `b`.
Only integrability of the second moment is needed. -/
public lemma integral_scale_increment {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ 2 f)
    (h₂ : ∀ t, 0 ≤ iteratedDeriv 2 f t ∧ iteratedDeriv 2 f t ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν2 : Integrable (fun y => y ^ 2) ν)
    (hmean : ∫ y, y ∂ν = 0) (hvar : ∫ y, y ^ 2 ∂ν = 1) :
    0 ≤ (∫ x, f (b * x) - f (a * x) ∂ν) ∧
    (∫ x, f (b * x) - f (a * x) ∂ν) ≤ M / 2 * (b ^ 2 - a ^ 2) := by
  let L := deriv f 0 * (b - a)
  let C := M / 2 * (b ^ 2 - a ^ 2)
  let r (x : ℝ) := f (b * x) - f (a * x) - L * x
  have hr (x : ℝ) : 0 ≤ r x ∧ r x ≤ C * x ^ 2 := centered_increment hf h₂ ha hab x
  have hm : Measurable r := by
    have hc := hf.continuous.measurable
    unfold r
    fun_prop
  have hi : Integrable r ν := by
    refine (hν2.const_mul C).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hr x).1]
    exact (hr x).2
  have hlin : Integrable (fun x => L * x) ν :=
    (((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      hν2).integrable one_le_two).const_mul L
  have he : (∫ x, f (b * x) - f (a * x) ∂ν) = ∫ x, r x ∂ν := by
    have eq (x : ℝ) : f (b * x) - f (a * x) = r x + L * x := (sub_add_cancel _ _).symm
    simp_rw [eq]
    rw [integral_add hi hlin, integral_const_mul, hmean, mul_zero, add_zero]
  rw [he]
  refine ⟨integral_nonneg (fun x => (hr x).1), ?_⟩
  have hh := integral_mono hi (hν2.const_mul C) (fun x => (hr x).2)
  rwa [integral_const_mul, hvar, mul_one] at hh

end SpinGlassUniv
