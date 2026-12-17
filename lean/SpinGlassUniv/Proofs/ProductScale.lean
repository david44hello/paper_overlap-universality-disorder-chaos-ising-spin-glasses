-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassUniv.Proofs.ProductSwap
public import SpinGlassUniv.Proofs.ScaleComparison
import Mathlib.Tactic.Linarith

/-!
# Comparing two scales of each independent input

Insert the new coefficients one at a time, keeping the product law fixed.
-/

open MeasureTheory

namespace SpinGlassUniv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Integrability under arbitrary deterministic coordinate rescaling. -/
public lemma integrable_scaled (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i, Integrable id (ν i)) (f : (ι → ℝ) → ℝ)
    (hint : ∀ (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)],
      (∀ i, Integrable id (μ i)) → Integrable f (Measure.pi μ))
    (c : ι → ℝ) :
    Integrable (fun x => f (fun j => c j * x j)) (Measure.pi ν) := by
  let s (j : ι) (y : ℝ) := c j * y
  let μ (j : ι) := (ν j).map (s j)
  have hm (j : ι) : Measurable (s j) := by unfold s; fun_prop
  have hp (j : ι) : IsProbabilityMeasure (μ j) := by unfold μ; infer_instance
  have hs (j : ι) : MeasurePreserving (s j) (ν j) (μ j) := ⟨hm j, rfl⟩
  refine (measurePreserving_pi ν μ hs).integrable_comp_of_integrable (hint μ ?_)
  intro j
  exact ((hs j).integrable_comp measurable_id.aestronglyMeasurable).mp ((hν j).const_mul (c j))

private lemma coordinate_increment (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (i : ι) (F G : (ι → ℝ) → ℝ)
    (hF : Integrable F (Measure.pi ν)) (hG : Integrable G (Measure.pi ν))
    (cost : ℝ) (hcost : ∀ x, (∫ y, G (Function.update x i y) - F (Function.update x i y) ∂ν i)
      ∈ Set.Icc (0 : ℝ) cost) :
    (∫ x, G x ∂Measure.pi ν) - (∫ x, F x ∂Measure.pi ν) ∈ Set.Icc (0 : ℝ) cost := by
  obtain ⟨he, hi⟩ := integral_resample ν ν i (fun _ _ => rfl) (fun x => G x - F x) (hG.sub hF)
  rw [← integral_sub hG hF, he]
  refine ⟨integral_nonneg (fun x => (hcost x).1), ?_⟩
  exact (integral_mono hi (integrable_const cost) (fun x => (hcost x).2)).trans_eq (by simp)

/-- Telescoping, with bounds for the change in each coordinate section. -/
public lemma product_scale_bounds (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (f : (ι → ℝ) → ℝ)
    (hint : ∀ c : ι → ℝ, Integrable (fun x => f (fun j => c j * x j)) (Measure.pi ν))
    (a b cost : ι → ℝ)
    (hcost : ∀ (i : ι) (x : ι → ℝ),
      (∫ y, f (Function.update x i (b i * y)) - f (Function.update x i (a i * y)) ∂ν i)
        ∈ Set.Icc (0 : ℝ) (cost i)) :
    (∫ x, f (fun j => b j * x j) ∂Measure.pi ν) -
      (∫ x, f (fun j => a j * x j) ∂Measure.pi ν) ∈ Set.Icc (0 : ℝ) (∑ i, cost i) := by
  let c (T : Finset ι) (j : ι) := if j ∈ T then b j else a j
  let F (T : Finset ι) (x : ι → ℝ) := f (fun j => c T j * x j)
  let E (T : Finset ι) := ∫ x, F T x ∂Measure.pi ν
  suffices ∀ T : Finset ι, E T - E ∅ ∈ Set.Icc (0 : ℝ) (∑ i ∈ T, cost i) by
    simpa [E, F, c] using this Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have step : E (insert i T) - E T ∈ Set.Icc (0 : ℝ) (cost i) := by
      apply coordinate_increment ν i (F T) (F (insert i T)) (hint _) (hint _)
      intro x
      let z (j : ι) := c T j * x j
      have hins (y : ℝ) : F (insert i T) (Function.update x i y) =
          f (Function.update z i (b i * y)) := by
        unfold F
        congr 1
        funext j
        by_cases h : j = i <;> simp [h, c, z]
      have hold (y : ℝ) : F T (Function.update x i y) =
          f (Function.update z i (a i * y)) := by
        unfold F
        congr 1
        funext j
        by_cases h : j = i <;> simp [h, hi, c, z]
      simp_rw [hins, hold]
      exact hcost i z
    rw [Finset.sum_insert hi]
    exact ⟨by linarith only [step.1, ih.1], by linarith only [step.2, ih.2]⟩

end SpinGlassUniv
