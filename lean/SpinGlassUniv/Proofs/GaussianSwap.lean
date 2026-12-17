-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassUniv.Proofs.ProductSwap
public import SpinGlassUniv.Proofs.OneCoordinate
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Ring

/-!
# Gaussian replacements with a Lindeberg cutoff
-/

open MeasureTheory ProbabilityTheory

namespace SpinGlassUniv

/-- Apply one-coordinate Taylor comparison to a selected set of independent
coordinates. The effective coordinate is `a i * x i`, and the derivatives are
bounded in that variable, before multiplying by `a i`. -/
public theorem gaussian_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hν2 : ∀ i, Integrable (fun y => y ^ 2) (ν i))
    (hνmean : ∀ i, ∫ y, y ∂(ν i) = 0) (hνvar : ∀ i, ∫ y, y ^ 2 ∂(ν i) = 1)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (S : Finset ι) (f : (ι → ℝ) → ℝ)
    (hint : ∀ (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)],
      (∀ i, Integrable id (μ i)) → Integrable f (Measure.pi μ))
    (M₂ M₃ ε : ℝ) (hε : 0 < ε)
    (hsec : ∀ (i : ι) (x : ι → ℝ), ∃ g : ℝ → ℝ, ContDiff ℝ 3 g ∧
      (∀ y, |iteratedDeriv 2 g y| ≤ M₂) ∧ (∀ y, |iteratedDeriv 3 g y| ≤ M₃) ∧
      ∀ y, f (Function.update x i y) = g (a i * y)) :
    |(∫ x, f x ∂Measure.pi ν) -
      ∫ x, f x ∂Measure.pi (fun j => if j ∈ S then gaussianReal 0 1 else ν j)| ≤
        M₂ * (∑ i ∈ S, a i ^ 2 *
          ∫ y, Set.indicator {z : ℝ | ε < |a i * z|} (fun z => z ^ 2) y ∂(ν i)) +
        M₃ / 6 * ε * (∑ i ∈ S, a i ^ 2) + M₃ / 3 * ∑ i ∈ S, a i ^ 3 := by
  have hm (i : ι) : MemLp id 2 (ν i) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr (hν2 i)
  let γ : ι → Measure ℝ := fun _ => gaussianReal 0 1
  have hγ (i : ι) : IsProbabilityMeasure (γ i) := by unfold γ; infer_instance
  have hi (T : Finset ι) (_ : T ⊆ S) :
      Integrable f (Measure.pi fun j => if j ∈ T then γ j else ν j) := by
    have hp (j : ι) : IsProbabilityMeasure (if j ∈ T then γ j else ν j) := by
      split <;> infer_instance
    apply hint
    intro j
    split
    · exact (memLp_id_gaussianReal' 2 (by simp)).integrable (by norm_num)
    · exact (hm j).integrable (by norm_num)
  let cost (i : ι) :=
    M₂ * a i ^ 2 * (∫ y, Set.indicator {z : ℝ | ε < |a i * z|} (fun z => z ^ 2) y ∂(ν i)) +
      M₃ / 6 * ε * a i ^ 2 + M₃ / 3 * a i ^ 3
  have hstep (i : ι) (_ : i ∈ S) (x : ι → ℝ) :
      |(∫ y, f (Function.update x i y) ∂ν i) -
        ∫ y, f (Function.update x i y) ∂γ i| ≤ cost i := by
    obtain ⟨g, hg, hg₂, hg₃, hgy⟩ := hsec i x
    simp_rw [hgy]
    rcases (ha i).eq_or_lt with h | h
    · simp [cost, ← h, γ]
    · exact lemma_2_5_proof (ν i) g M₂ M₃ hg hg₂ hg₃ id (hm i) (hνmean i) (hνvar i) (a i) ε h hε
  refine (product_swap ν γ f S hi cost hstep).trans (le_of_eq ?_)
  dsimp only [cost]
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

end SpinGlassUniv
