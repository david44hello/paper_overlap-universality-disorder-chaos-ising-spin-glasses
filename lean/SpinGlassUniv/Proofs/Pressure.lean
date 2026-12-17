-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassUniv.Proofs.Counting
public import SpinGlassUniv.Proofs.GaussianSwap
public import SpinGlassUniv.Proofs.PressureSlice
public import SpinGlassUniv.Proofs.TiltDerivs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universality of the constrained pressure for finite mixtures
-/

open MeasureTheory ProbabilityTheory

namespace SpinGlassUniv

/-- The squared coefficient divided by the volume is the weight of one
ordered tuple in the Lindeberg average. -/
private lemma normalized_coeff_sq (N : ℕ) (hN : 0 < N) (b : ℕ → ℝ) (p : ℕ) :
    1 / (N : ℝ) * coeff N b p ^ 2 = b p ^ 2 * ((N : ℝ) ^ p)⁻¹ := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← div_eq_mul_inv, eq_div_iff (pow_pos h p).ne', mul_assoc,
    mul_comm (coeff N b p ^ 2), coeff_sq_term hN b p]
  field_simp

private lemma sum_weighted_tail (N : ℕ) (hN : 0 < N) (P : Finset ℕ) (b : ℕ → ℝ)
    (ν : Coupling N P → Measure ℝ) (ε : ℝ) :
    (1 / (N : ℝ)) * (∑ k : Coupling N P, coeff N b k.1 ^ 2 *
      ∫ y, Set.indicator {z : ℝ | ε < |coeff N b k.1 * z|} (fun z => z ^ 2) y ∂(ν k))
      = ∑ p : P, b p ^ 2 * lindebergL N P b ν p ε := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold lindebergL
  dsimp only
  rw [← Finset.mul_sum, ← mul_assoc, normalized_coeff_sq N hN, mul_assoc]

/-- Proposition 2.7, finite mixtures, by conditioning one coordinate at a time. -/
public theorem prop_2_7_finite_mixtures_proof (N : ℕ) (hN : 0 < N) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Even p ∧ 2 ≤ p) (b : ℕ → ℝ) (hb : ∀ p, 0 ≤ b p)
    (ν : Coupling N P → Measure ℝ) [∀ k, IsProbabilityMeasure (ν k)]
    (hν2 : ∀ k, Integrable (fun y => y ^ 2) (ν k))
    (hνmean : ∀ k, ∫ y, y ∂(ν k) = 0) (hνvar : ∀ k, ∫ y, y ^ 2 ∂(ν k) = 1)
    (d : ℕ) (hd : 1 ≤ d) (βbar : ℝ) (β : Fin d → ℝ) (hβ : ∀ l, 0 ≤ β l ∧ β l ≤ βbar) (h : ℝ)
    (C : Finset (Fin d → Fin N → Bool)) (hC : C.Nonempty) (Ψ : (Fin d → Fin N → Bool) → ℝ)
    (ε : ℝ) (hε : 0 < ε) (_hε1 : ε ≤ 1) :
    |∫ x, constrainedPressure N P b d β h C Ψ x ∂(Measure.pi ν)
        - ∫ x, constrainedPressure N P b d β h C Ψ x ∂(Measure.pi fun _ => gaussianReal 0 1)|
      ≤ ((d : ℝ) * βbar) ^ 2 * ∑ p : P, b p ^ 2 * lindebergL N P b ν p ε
        + ((d : ℝ) * βbar) ^ 3 / 3 * (∑ p ∈ P, b p ^ 2) * ε
        + 2 * ((d : ℝ) * βbar) ^ 3 / 3 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ p ∈ P, b p ^ 3 := by
  let B := (d : ℝ) * βbar
  let u := 1 / (N : ℝ)
  let f := constrainedPressure N P b d β h C Ψ
  let a (k : Coupling N P) := coeff N b k.1
  have hu : 0 ≤ u := by unfold u; positivity
  have hB : 0 ≤ B := by
    have ht := (hβ ⟨0, hd⟩).1.trans (hβ ⟨0, hd⟩).2
    unfold B
    positivity
  have ha (k : Coupling N P) : 0 ≤ a k :=
    mul_nonneg (hb _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hsec (k : Coupling N P) (x : Coupling N P → ℝ) :
      ∃ g : ℝ → ℝ, ContDiff ℝ 3 g ∧
        (∀ y, |iteratedDeriv 2 g y| ≤ u * B ^ 2) ∧
        (∀ y, |iteratedDeriv 3 g y| ≤ u * (2 * B ^ 3)) ∧
        ∀ y, f (Function.update x k y) = g (a k * y) := by
    obtain ⟨μ, s, hμ, hμpos, hs, he⟩ := pressure_slice b βbar β hβ h C hC Ψ k x
    have hh := lemma_2_4_proof μ s s B B hμ hμpos hs hs
    refine ⟨fun z => u * logTiltMass μ s z, contDiff_const.mul (hh 0).1, ?_, ?_, he⟩
    · intro y
      obtain ⟨_, _, _, hlo, hhi, _⟩ := hh y
      rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg hu, abs_of_nonneg hlo]
      exact mul_le_mul_of_nonneg_left hhi hu
    · intro y
      rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg hu]
      exact mul_le_mul_of_nonneg_left (hh y).2.2.2.2.2.1 hu
  have hswap := gaussian_swap ν hν2 hνmean hνvar a ha Finset.univ f
    (fun μ _ hi => integrable_pressure b β h C hC Ψ μ hi)
    (u * B ^ 2) (u * (2 * B ^ 3)) ε hε hsec
  simp only [Finset.mem_univ, ite_true] at hswap
  refine hswap.trans ?_
  obtain ⟨hsq, hcub, hle⟩ := eq_1_proof N hN P (fun p hp => (hP p hp).2) b hb
  have htail := sum_weighted_tail N hN P b ν ε
  have hc := mul_le_mul_of_nonneg_left (hcub.trans_le hle)
      (show 0 ≤ 2 * B ^ 3 / 3 by positivity)
  rw [← htail, ← hsq]
  unfold u a B at *
  linarith only [hc]

end SpinGlassUniv
