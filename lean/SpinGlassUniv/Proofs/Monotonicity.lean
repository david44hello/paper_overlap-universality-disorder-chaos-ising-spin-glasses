-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassUniv.Proofs.ProductScale
public import SpinGlassUniv.Proofs.PressureSlice
public import SpinGlassUniv.Proofs.TiltDerivs
public import SpinGlassUniv.Proofs.Counting

/-!
# Monotonicity in the mixture coefficients

The same coupling law is used at both endpoints. All changes are in the
scales. This allows a comparison one coordinate at a time, with no exchange
of differentiation and expectation.
-/

open MeasureTheory ProbabilityTheory

namespace SpinGlassUniv

variable {N d : ℕ} {P : Finset ℕ}

private lemma pressure_unit_scale (b : ℕ → ℝ) (β : Fin d → ℝ) (h : ℝ)
    (C : Finset (Fin d → Fin N → Bool)) (Ψ : (Fin d → Fin N → Bool) → ℝ)
    (x : Coupling N P → ℝ) :
    constrainedPressure N P (fun _ => 1) d β h C Ψ (fun k => b k.1 * x k) =
      constrainedPressure N P b d β h C Ψ x := by
  have hh (σ : Fin N → Bool) :
      hamiltonian N P (fun _ => 1) (fun k => b k.1 * x k) σ = hamiltonian N P b x σ := by
    unfold hamiltonian
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold coeff
    ring
  simp only [constrainedPressure, hh]

private lemma square_coeff_sum (N : ℕ) (hN : 0 < N) (P : Finset ℕ) (b : ℕ → ℝ) :
    (1 / (N : ℝ)) * (∑ k : Coupling N P, coeff N b k.1 ^ 2) = ∑ p ∈ P, b p ^ 2 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [sum_coupling_fst (fun p => coeff N b p ^ 2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_sq_term hN b p]
  field_simp

/-- Pressure gain when rescaling a single coordinate, uniformly in the others. -/
private lemma pressure_scale_step (b b' : ℕ → ℝ) (hb : ∀ p, 0 ≤ b p)
    (hbb' : ∀ p ∈ P, b p ≤ b' p) (βbar : ℝ) (β : Fin d → ℝ)
    (hβ : ∀ l, 0 ≤ β l ∧ β l ≤ βbar) (h : ℝ)
    (C : Finset (Fin d → Fin N → Bool)) (hC : C.Nonempty) (Ψ : (Fin d → Fin N → Bool) → ℝ)
    (k : Coupling N P) (x : Coupling N P → ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun y => y ^ 2) ν)
    (hmean : ∫ y, y ∂ν = 0) (hvar : ∫ y, y ^ 2 ∂ν = 1) :
    (∫ y, constrainedPressure N P (fun _ => 1) d β h C Ψ (Function.update x k (b' k.1 * y)) -
      constrainedPressure N P (fun _ => 1) d β h C Ψ (Function.update x k (b k.1 * y)) ∂ν)
      ∈ Set.Icc (0 : ℝ) (1 / (N : ℝ) * (((d : ℝ) * βbar) ^ 2 / 2 *
        (coeff N b' k.1 ^ 2 - coeff N b k.1 ^ 2))) := by
  let B := (d : ℝ) * βbar
  obtain ⟨μ, s, hμ, hpos, hs, he⟩ :=
    pressure_slice (fun _ => 1) βbar β hβ h C hC Ψ k x
  have htilt := lemma_2_4_proof μ s s B B hμ hpos hs hs
  have hder (t : ℝ) : 0 ≤ iteratedDeriv 2 (logTiltMass μ s) t ∧
      iteratedDeriv 2 (logTiltMass μ s) t ≤ B ^ 2 := by
    obtain ⟨_, _, _, hlo, hhi, _⟩ := htilt t
    exact ⟨hlo, hhi⟩
  have ha : 0 ≤ coeff N b k.1 := mul_nonneg (hb _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hab : coeff N b k.1 ≤ coeff N b' k.1 :=
    mul_le_mul_of_nonneg_right (hbb' _ k.1.property) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hstep := integral_scale_increment ((htilt 0).1.of_succ) hder ha hab ν hν2 hmean hvar
  have hm (v : ℕ → ℝ) (y : ℝ) :
      coeff N (fun _ => 1) k.1 * (v k.1 * y) = coeff N v k.1 * y := by
    unfold coeff
    ring
  simp_rw [he, hm b', hm b, ← mul_sub]
  rw [integral_const_mul]
  have hn : 0 ≤ 1 / (N : ℝ) := by positivity
  exact ⟨mul_nonneg hn hstep.1, mul_le_mul_of_nonneg_left hstep.2 hn⟩

/-- Lemma 2.6, the two inequalities for finite mixtures. -/
public theorem lemma_2_6_finite_mixtures_proof (N : ℕ) (hN : 0 < N) (P : Finset ℕ)
    (_hP : ∀ p ∈ P, Even p ∧ 2 ≤ p) (b b' : ℕ → ℝ) (hb : ∀ p, 0 ≤ b p)
    (hbb' : ∀ p ∈ P, b p ≤ b' p)
    (ν : Coupling N P → Measure ℝ) [∀ k, IsProbabilityMeasure (ν k)]
    (hν2 : ∀ k, Integrable (fun y => y ^ 2) (ν k))
    (hνmean : ∀ k, ∫ y, y ∂(ν k) = 0) (hνvar : ∀ k, ∫ y, y ^ 2 ∂(ν k) = 1)
    (d : ℕ) (_hd : 1 ≤ d) (βbar : ℝ) (β : Fin d → ℝ) (hβ : ∀ l, 0 ≤ β l ∧ β l ≤ βbar) (h : ℝ)
    (C : Finset (Fin d → Fin N → Bool)) (hC : C.Nonempty) (Ψ : (Fin d → Fin N → Bool) → ℝ) :
    0 ≤ ∫ x, constrainedPressure N P b' d β h C Ψ x ∂(Measure.pi ν)
        - ∫ x, constrainedPressure N P b d β h C Ψ x ∂(Measure.pi ν) ∧
    ∫ x, constrainedPressure N P b' d β h C Ψ x ∂(Measure.pi ν)
        - ∫ x, constrainedPressure N P b d β h C Ψ x ∂(Measure.pi ν)
      ≤ ((d : ℝ) * βbar) ^ 2 / 2 * ∑ p ∈ P, (b' p ^ 2 - b p ^ 2) := by
  let f := constrainedPressure N P (fun _ => 1) d β h C Ψ
  let cost (k : Coupling N P) := 1 / (N : ℝ) * (((d : ℝ) * βbar) ^ 2 / 2 *
    (coeff N b' k.1 ^ 2 - coeff N b k.1 ^ 2))
  have hi (k : Coupling N P) : Integrable id (ν k) :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (hν2 k)).integrable one_le_two
  have hint := integrable_scaled ν hi f
    (fun μ _ hμ => integrable_pressure (fun _ => 1) β h C hC Ψ μ hμ)
  have hcmp := product_scale_bounds ν f hint (fun k => b k.1) (fun k => b' k.1) cost
    (fun k x => pressure_scale_step b b' hb hbb' βbar β hβ h C hC Ψ k x (ν k)
      (hν2 k) (hνmean k) (hνvar k))
  have hsum : (∑ k, cost k) = ((d : ℝ) * βbar) ^ 2 / 2 * ∑ p ∈ P, (b' p ^ 2 - b p ^ 2) := by
    unfold cost
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_left_comm,
      mul_sub, square_coeff_sum N hN P b', square_coeff_sum N hN P b, Finset.sum_sub_distrib]
  unfold f at hcmp
  simp_rw [pressure_unit_scale b' β h C Ψ, pressure_unit_scale b β h C Ψ, hsum] at hcmp
  exact hcmp

end SpinGlassUniv
