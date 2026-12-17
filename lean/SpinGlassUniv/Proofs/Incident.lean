-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassUniv.Proofs.IncidentCount
public import SpinGlassUniv.Proofs.GaussianSwap
public import SpinGlassUniv.Proofs.PressureSlice
public import SpinGlassUniv.Proofs.TiltDerivs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian replacement at the last site
-/

open MeasureTheory ProbabilityTheory

namespace SpinGlassUniv

variable {N n : ℕ} {P : Finset ℕ}

/-- A normalized exponential average is bounded by the test bound. -/
private lemma replica_bound (b : ℕ → ℝ) (β : Fin n → ℝ) (h : ℝ)
    (F : (Fin n → Fin N → Bool) → ℝ) (M : ℝ) (hF : ∀ σ, |F σ| ≤ M)
    (x : Coupling N P → ℝ) :
    |replicaGibbsAvg N P b n β h F x| ≤ M := by
  let w (σ : Fin n → Fin N → Bool) := Real.exp (replicaExponent N P b n β h x σ)
  have hw (σ : Fin n → Fin N → Bool) : 0 < w σ := Real.exp_pos _
  have hz : 0 < ∑ σ, w σ := Finset.sum_pos (fun σ _ => hw σ) Finset.univ_nonempty
  change |(∑ σ, w σ * F σ) / ∑ σ, w σ| ≤ M
  rw [abs_div, abs_of_pos hz, div_le_iff₀ hz, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [abs_mul, abs_of_pos (hw σ), mul_comm M]
  exact mul_le_mul_of_nonneg_left (hF σ) (hw σ).le

private lemma integrable_replica (b : ℕ → ℝ) (β : Fin n → ℝ) (h : ℝ)
    (F : (Fin n → Fin N → Bool) → ℝ) (M : ℝ) (hF : ∀ σ, |F σ| ≤ M)
    (μ : Coupling N P → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)] :
    Integrable (replicaGibbsAvg N P b n β h F) (Measure.pi μ) := by
  have hm : Measurable (replicaGibbsAvg N P b n β h F) := by
    unfold replicaGibbsAvg replicaExponent hamiltonian
    fun_prop
  exact (integrable_const M).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact replica_bound b β h F M hF x)

private lemma replica_slice (b : ℕ → ℝ) (βbar : ℝ) (β : Fin n → ℝ)
    (hβ : ∀ l, 0 ≤ β l ∧ β l ≤ βbar) (h : ℝ)
    (F : (Fin n → Fin N → Bool) → ℝ) (k : Coupling N P) (x : Coupling N P → ℝ) :
    ∃ μ s : (Fin n → Fin N → Bool) → ℝ,
      (∀ σ, 0 ≤ μ σ) ∧ 0 < ∑ σ, μ σ ∧ (∀ σ, |s σ| ≤ n * βbar) ∧
      ∀ y, replicaGibbsAvg N P b n β h F (Function.update x k y) =
        tiltAvg μ s F (coeff N b k.1 * y) := by
  let μ (σ : Fin n → Fin N → Bool) :=
    Real.exp (replicaExponent N P b n β h (Function.update x k 0) σ)
  let s (σ : Fin n → Fin N → Bool) := ∑ l, β l * spinProd (σ l) k.2
  refine ⟨μ, s, fun σ => (Real.exp_pos _).le,
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty,
    fun σ => abs_replica_statistic (P := P) (N := N) βbar β hβ σ k, ?_⟩
  intro y
  have hfac (σ : Fin n → Fin N → Bool) :
      Real.exp (replicaExponent N P b n β h (Function.update x k y) σ) =
        μ σ * Real.exp (coeff N b k.1 * y * s σ) := by
    rw [replicaExponent_update, Real.exp_add]
  simp only [replicaGibbsAvg, hfac, tiltAvg, tiltMass]

/-- Proposition 2.11, finite mixtures. The background variables off the incident
set keep their original laws throughout the comparison. -/
public theorem prop_2_11_finite_mixtures_proof (N : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Even p ∧ 2 ≤ p) (b : ℕ → ℝ) (hb : ∀ p, 0 ≤ b p)
    (ν : Coupling (N + 1) P → Measure ℝ) [∀ k, IsProbabilityMeasure (ν k)]
    (hν2 : ∀ k, Integrable (fun y => y ^ 2) (ν k))
    (hνmean : ∀ k, ∫ y, y ∂(ν k) = 0) (hνvar : ∀ k, ∫ y, y ^ 2 ∂(ν k) = 1)
    (n : ℕ) (hn : 1 ≤ n) (βbar : ℝ) (β : Fin n → ℝ) (hβ : ∀ l, 0 ≤ β l ∧ β l ≤ βbar) (h : ℝ)
    (F : (Fin n → Fin (N + 1) → Bool) → ℝ) (M : ℝ) (hF : ∀ σ, |F σ| ≤ M)
    (ε : ℝ) (hε : 0 < ε) (_hε1 : ε ≤ 1) :
    |∫ x, replicaGibbsAvg (N + 1) P b n β h F x ∂(Measure.pi ν)
        - ∫ x, replicaGibbsAvg (N + 1) P b n β h F x ∂(Measure.pi (incidentGaussian ν))|
      ≤ M * (8 * ((n : ℝ) * βbar) ^ 2 *
            (∑ k : Coupling (N + 1) P, if IsIncident k then coeff (N + 1) b k.1 ^ 2 *
              ∫ y, Set.indicator {z : ℝ | ε < |coeff (N + 1) b k.1 * z|} (fun z => z ^ 2) y ∂(ν k)
              else 0)
          + 32 / 3 * ((n : ℝ) * βbar) ^ 3 * (∑ p ∈ P, (p : ℝ) * b p ^ 2) * ε
          + 64 / 3 * ((n : ℝ) * βbar) ^ 3 * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))
              * ∑ p ∈ P, (p : ℝ) * b p ^ 3) := by
  let B := (n : ℝ) * βbar
  let a (k : Coupling (N + 1) P) := coeff (N + 1) b k.1
  let f := replicaGibbsAvg (N + 1) P b n β h F
  let S := Finset.univ.filter (@IsIncident N P)
  have hB : 0 ≤ B := by
    have ht := (hβ ⟨0, hn⟩).1.trans (hβ ⟨0, hn⟩).2
    unfold B
    positivity
  have hM := (abs_nonneg _).trans (hF (fun _ _ => true))
  have ha (k : Coupling (N + 1) P) : 0 ≤ a k :=
    mul_nonneg (hb _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hsec (k : Coupling (N + 1) P) (x : Coupling (N + 1) P → ℝ) :
      ∃ g : ℝ → ℝ, ContDiff ℝ 3 g ∧
        (∀ y, |iteratedDeriv 2 g y| ≤ 8 * B ^ 2 * M) ∧
        (∀ y, |iteratedDeriv 3 g y| ≤ 64 * B ^ 3 * M) ∧
        ∀ y, f (Function.update x k y) = g (a k * y) := by
    obtain ⟨μ, s, hμ, hμpos, hs, he⟩ := replica_slice b βbar β hβ h F k x
    have hh := lemma_2_4_proof μ s F B M hμ hμpos hs hF
    exact ⟨tiltAvg μ s F, (hh 0).2.1, fun y => (hh y).2.2.2.2.2.2.2.1,
      fun y => (hh y).2.2.2.2.2.2.2.2, he⟩
  have hswap := gaussian_swap ν hν2 hνmean hνvar a ha S f
    (fun μ _ _ => integrable_replica b β h F M hF μ)
    (8 * B ^ 2 * M) (64 * B ^ 3 * M) ε hε hsec
  have heq : (fun j => if j ∈ S then gaussianReal 0 1 else ν j) = incidentGaussian ν := by
    funext j
    simp [S, incidentGaussian]
  rw [heq] at hswap
  refine hswap.trans ?_
  obtain ⟨hsq, hcub⟩ := incident_coeff_bounds N P (fun p hp => (hP p hp).2) b hb
  have h₂ := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 64 * B ^ 3 * M / 6 * ε by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hcub (show 0 ≤ 64 * B ^ 3 * M / 3 by positivity)
  rw [← Finset.sum_filter]
  unfold S a B at *
  linarith only [h₂, h₃]

end SpinGlassUniv
