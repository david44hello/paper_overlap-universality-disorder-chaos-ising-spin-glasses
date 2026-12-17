-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassUniv.Proofs.Pressure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Pressure comparison in the thermodynamic limit for finite mixtures
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace SpinGlassUniv

/-- Proposition 2.7. For each sufficiently small cutoff the eventual bound
holds as the number of sites grows. The starting size may depend on the cutoff. -/
public theorem prop_2_7_limit_finite_mixtures_proof
    (P : Finset ℕ) (_hP : ∀ p ∈ P, Even p ∧ 2 ≤ p)
    (b : ℕ → ℝ) (_hb : ∀ p, 0 ≤ b p) (ν : (N : ℕ) → Coupling N P → Measure ℝ)
    (hadm : ∀ ε > 0, ∀ p : P,
      Filter.Tendsto (fun N => lindebergL N P b (ν N) p ε) Filter.atTop (nhds 0))
    (B : ℝ) (hB : 0 ≤ B) :
    ∀ η > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ᶠ N in Filter.atTop,
      B ^ 2 * ∑ p : P, b p ^ 2 * lindebergL N P b (ν N) p ε
        + B ^ 3 / 3 * (∑ p ∈ P, b p ^ 2) * ε
        + 2 * B ^ 3 / 3 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ p ∈ P, b p ^ 3 ≤ η := by
  let A := B ^ 3 / 3 * (∑ p ∈ P, b p ^ 2)
  have ha : 0 ≤ A := by unfold A; positivity
  intro η hη
  have hp : 0 < A + 1 := by positivity
  refine ⟨η / (A + 1), div_pos hη hp, fun ε hε hle => ?_⟩
  have hsmall : A * ε < η := by
    have hh := (le_div_iff₀ hp).mp hle
    linarith
  let L (N : ℕ) := ∑ p : P, b p ^ 2 * lindebergL N P b (ν N) p ε
  have hsum : Tendsto L atTop (𝓝 0) := by
    simpa only [L, mul_zero, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun p _ => (hadm ε hε p).const_mul (b p ^ 2))
  have hdecay : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).comp tendsto_natCast_atTop_atTop
  have ht := ((hsum.const_mul (B ^ 2)).add_const (A * ε)).add
    ((hdecay.const_mul (2 * B ^ 3 / 3)).mul_const (∑ p ∈ P, b p ^ 3))
  simp only [mul_zero, zero_mul, add_zero, zero_add] at ht
  exact (ht.eventually (gt_mem_nhds hsmall)).mono fun _ hlt => hlt.le

/-- Corollary 2.8. Transfer the given Gaussian pressure limit to independent
couplings satisfying the averaged Lindeberg condition. -/
public theorem cor_2_8_finite_mixtures_proof
    (P : Finset ℕ) (hP : ∀ p ∈ P, Even p ∧ 2 ≤ p)
    (b : ℕ → ℝ) (hb : ∀ p, 0 ≤ b p) (ν : (N : ℕ) → Coupling N P → Measure ℝ)
    [∀ N k, IsProbabilityMeasure (ν N k)]
    (hν2 : ∀ N k, Integrable (fun y => y ^ 2) (ν N k))
    (hνmean : ∀ N k, ∫ y, y ∂(ν N k) = 0) (hνvar : ∀ N k, ∫ y, y ^ 2 ∂(ν N k) = 1)
    (hadm : ∀ ε > 0, ∀ p : P,
      Filter.Tendsto (fun N => lindebergL N P b (ν N) p ε) Filter.atTop (nhds 0))
    (β h parisi : ℝ) (hβ : 0 ≤ β)
    (hParisi : Filter.Tendsto (fun N => ∫ x, constrainedPressure N P b 1 (fun _ => β) h Finset.univ
        (fun _ => 0) x ∂(Measure.pi fun _ : Coupling N P => gaussianReal 0 1))
      Filter.atTop (nhds parisi)) :
    Filter.Tendsto (fun N => ∫ x, constrainedPressure N P b 1 (fun _ => β) h Finset.univ
        (fun _ => 0) x ∂(Measure.pi (ν N)))
      Filter.atTop (nhds parisi) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hhalf := half_pos hη
  obtain ⟨ε₀, hp, hρ⟩ :=
    prop_2_7_limit_finite_mixtures_proof P hP b hb ν hadm β hβ _ hhalf
  let ε := min ε₀ 1
  have he : 0 < ε := lt_min hp zero_lt_one
  have hg := Metric.tendsto_nhds.mp hParisi (η / 2) hhalf
  filter_upwards [eventually_gt_atTop 0, hρ ε he (min_le_left _ _), hg] with N hN herr hnear
  have hcmp := prop_2_7_finite_mixtures_proof N hN P hP b hb (ν N) (hν2 N)
    (hνmean N) (hνvar N) 1 le_rfl β (fun _ => β) (fun _ => ⟨hβ, le_rfl⟩) h
    Finset.univ Finset.univ_nonempty (fun _ => 0) ε he (min_le_right _ _)
  simp only [Nat.cast_one, one_mul] at hcmp
  have hd := hcmp.trans herr
  rw [← Real.dist_eq] at hd
  exact lt_of_le_of_lt (dist_triangle _ _ _)
    ((add_lt_add_of_le_of_lt hd hnear).trans_eq (add_halves η))

end SpinGlassUniv
