-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassUniv.Defs.SK
public import SpinGlassUniv.Proofs.SKGauge
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Theorem 7.1, "Cancellation and counting": the single-term test is even

Negating a whole row of couplings incident to `k` is a row reversal, so `L_N` is unchanged.
The product of standard Gaussians is invariant under `y ↦ -y`, so averaging over the other incident
couplings turns the remaining coordinate `x` into `-x` without changing the average.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlassUniv

/-- Negating the row is a row reversal of the matrix with that row. -/
theorem setRow_neg_eq_flipRow {N : ℕ} (k : Fin N) (r : Fin N → ℝ) (X : Fin N → Fin N → ℝ) :
    setRow k (-r) X = flipRow k (setRow k r X) := by
  funext i j
  by_cases hi : i = k
  · simp [setRow, flipRow, hi]
  · by_cases hj : j = k
    · simp [setRow, flipRow, hi, hj]
    · simp [setRow, flipRow, hi, hj]

theorem skLogZ_setRow_neg {N : ℕ} (β : ℝ) (k : Fin N) (r : Fin N → ℝ) (X : Fin N → Fin N → ℝ) :
    skLogZ β (setRow k (-r) X) = skLogZ β (setRow k r X) := by
  rw [setRow_neg_eq_flipRow, thm_7_1_row_reversal_proof]

theorem update_neg_neg {N : ℕ} (y : Fin N → ℝ) (j₀ : Fin N) (x : ℝ) :
    Function.update (-y) j₀ (-x) = -(Function.update y j₀ x) := by
  funext i
  by_cases hi : i = j₀
  · subst hi; simp
  · simp [Function.update_of_ne hi]

theorem measurePreserving_neg_gaussianReal :
    MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
  ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩

theorem measurePreserving_neg_pi_gaussianReal (N : ℕ) :
    MeasurePreserving (MeasurableEquiv.neg (Fin N → ℝ))
      (Measure.pi fun _ : Fin N => gaussianReal 0 1)
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
  measurePreserving_pi _ _ (fun _ => measurePreserving_neg_gaussianReal)

theorem thm_7_1_single_term_even_proof {N : ℕ} (β : ℝ) (X : Fin N → Fin N → ℝ) (k j₀ : Fin N)
    (ψ : ℝ → ℝ) (x : ℝ) :
    ∫ y, ψ (skLogZ β (setRow k (Function.update y j₀ (-x)) X))
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)
      = ∫ y, ψ (skLogZ β (setRow k (Function.update y j₀ x) X))
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) := by
  rw [← (measurePreserving_neg_pi_gaussianReal N).integral_comp'
    (fun y => ψ (skLogZ β (setRow k (Function.update y j₀ (-x)) X)))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
  simp only [MeasurableEquiv.neg_apply]
  rw [update_neg_neg, skLogZ_setRow_neg]

end SpinGlassUniv
