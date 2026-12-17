-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Replacing a finite family of independent coordinates

The bounds for the one-variable integrals must hold uniformly in all the other
coordinates. The test itself may be unbounded, provided it is integrable at
each intermediate product law.
-/

open MeasureTheory

namespace SpinGlassUniv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sample all coordinates under the old law, then redraw coordinate `i`.
On rectangles the old factor at `i` disappears because its total mass is one. -/
private lemma resample_preserving (μ ν : ι → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (i : ι) (heq : ∀ j, j ≠ i → μ j = ν j) :
    MeasurePreserving (fun z : (ι → ℝ) × ℝ => Function.update z.1 i z.2)
      ((Measure.pi μ).prod (ν i)) (Measure.pi ν) := by
  have hm : Measurable (fun z : (ι → ℝ) × ℝ => Function.update z.1 i z.2) := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j = i
    · subst j
      simpa only [Function.update_self] using
        (measurable_snd : Measurable (fun z : (ι → ℝ) × ℝ => z.2))
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  have hrect : (fun z : (ι → ℝ) × ℝ => Function.update z.1 i z.2) ⁻¹' Set.univ.pi s =
      ((↑(Finset.univ.erase i) : Set ι).pi s) ×ˢ s i := by
    ext z
    simp only [Set.mem_preimage, Set.update_mem_pi_iff, Set.mem_univ, true_implies,
      Set.mem_prod, Finset.coe_erase, Finset.coe_univ]
  rw [Measure.map_apply hm (.univ_pi hs), hrect, Measure.prod_prod, Measure.pi_pi_finset,
    ← Finset.prod_erase_mul _ (fun j => ν j (s j)) (Finset.mem_univ i)]
  exact congrArg (· * ν i (s i)) (Finset.prod_congr rfl fun j hj => by
    rw [heq j (Finset.ne_of_mem_erase hj)])

/-- Disintegrate one product integral against a common background law. -/
public lemma integral_resample (μ ν : ι → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (i : ι) (heq : ∀ j, j ≠ i → μ j = ν j)
    (f : (ι → ℝ) → ℝ) (hf : Integrable f (Measure.pi ν)) :
    (∫ x, f x ∂Measure.pi ν) =
      (∫ x, ∫ y, f (Function.update x i y) ∂ν i ∂Measure.pi μ) ∧
    Integrable (fun x => ∫ y, f (Function.update x i y) ∂ν i) (Measure.pi μ) := by
  have hp := resample_preserving μ ν i heq
  have hg := hp.integrable_comp_of_integrable hf
  refine ⟨?_, hg.integral_prod_left⟩
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
    (hp.map_eq.symm ▸ hf.aestronglyMeasurable)]
  exact integral_prod _ hg

/-- Resampling one coordinate incurs at most the uniform cost on its sections. -/
private lemma product_step (μ ν : ι → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (i : ι) (heq : ∀ j, j ≠ i → μ j = ν j)
    (f : (ι → ℝ) → ℝ) (hf : Integrable f (Measure.pi μ)) (hg : Integrable f (Measure.pi ν))
    (cost : ℝ) (hcost : ∀ x, |(∫ y, f (Function.update x i y) ∂μ i) -
      ∫ y, f (Function.update x i y) ∂ν i| ≤ cost) :
    |(∫ x, f x ∂Measure.pi μ) - ∫ x, f x ∂Measure.pi ν| ≤ cost := by
  obtain ⟨h₁, hi⟩ := integral_resample μ μ i (fun _ _ => rfl) f hf
  obtain ⟨h₂, hj⟩ := integral_resample μ ν i heq f hg
  rw [h₁, h₂, ← integral_sub hi hj, ← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le_const (C := cost) ?_)
  · simp
  · exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hcost x

/-- A finite Lindeberg replacement bound, with the error summed only over
the coordinates selected for replacement. -/
public theorem product_swap (μ ν : ι → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (f : (ι → ℝ) → ℝ) (S : Finset ι)
    (hint : ∀ T ⊆ S, Integrable f (Measure.pi fun j => if j ∈ T then ν j else μ j))
    (cost : ι → ℝ)
    (hcost : ∀ i ∈ S, ∀ x, |(∫ y, f (Function.update x i y) ∂μ i) -
      ∫ y, f (Function.update x i y) ∂ν i| ≤ cost i) :
    |(∫ x, f x ∂Measure.pi μ) -
      ∫ x, f x ∂Measure.pi (fun j => if j ∈ S then ν j else μ j)| ≤ ∑ i ∈ S, cost i := by
  let ρ (T : Finset ι) (j : ι) := if j ∈ T then ν j else μ j
  have hprob (T : Finset ι) (j : ι) : IsProbabilityMeasure (ρ T j) := by
    unfold ρ
    split <;> infer_instance
  let E (T : Finset ι) := ∫ x, f x ∂Measure.pi (ρ T)
  suffices ∀ T ⊆ S, |E ∅ - E T| ≤ ∑ i ∈ T, cost i by
    have h0 : ρ ∅ = μ := by ext1; simp [ρ]
    simpa only [E, h0] using this S (Finset.Subset.refl S)
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    intro hT
    have hsub := (Finset.subset_insert i T).trans hT
    have heq (j : ι) (hj : j ≠ i) : ρ T j = ρ (insert i T) j := by simp [ρ, hj]
    have hstep : |E T - E (insert i T)| ≤ cost i := by
      apply product_step (ρ T) (ρ (insert i T)) i heq f (hint T hsub) (hint _ hT)
      simpa only [ρ, hi, Finset.mem_insert_self, ite_false, ite_true] using
        hcost i (hT (Finset.mem_insert_self _ _))
    rw [Finset.sum_insert hi, add_comm]
    exact (abs_sub_le (E ∅) (E T) (E (insert i T))).trans (add_le_add (ih hsub) hstep)

end SpinGlassUniv
