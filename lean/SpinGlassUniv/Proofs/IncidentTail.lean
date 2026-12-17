-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassUniv.Proofs.IncidentCount
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Vanishing of the incident Lindeberg tail for a common coupling law
-/

open MeasureTheory Filter Topology

namespace SpinGlassUniv

private lemma square_tail_nonneg (ν : Measure ℝ) (s : Set ℝ) :
    0 ≤ ∫ y, Set.indicator s (fun z => z ^ 2) y ∂ν :=
  integral_nonneg (fun y => Set.indicator_nonneg (fun z _ => sq_nonneg z) y)

/-- Finite second moment suffices, with no rate assumption at infinity. -/
private lemma square_tail_tendsto (ν : Measure ℝ) (hν : Integrable (fun y => y ^ 2) ν)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => ∫ y, Set.indicator {z : ℝ | ε < |a N * z|}
        (fun z => z ^ 2) y ∂ν) atTop (𝓝 0) := by
  have hz : (∫ _ : ℝ, (0 : ℝ) ∂ν) = 0 := integral_zero _ _
  rw [← hz]
  apply tendsto_integral_of_dominated_convergence (fun y => y ^ 2) _ hν
  · intro N
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, Set.indicator]
      split <;> simp [abs_of_nonneg (sq_nonneg y), sq_nonneg]
  · refine ae_of_all _ fun y => ?_
    have hlim : Tendsto (fun N => |a N * y|) atTop (𝓝 0) := by
      simpa using (ha.mul_const y).abs
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with N hN
    have hnot : ¬ ε < |a N * y| := not_lt.mpr hN.le
    simp only [Set.indicator, Set.mem_ofPred_eq, hnot, ite_false]
  · intro N
    exact (hν.indicator (measurableSet_lt measurable_const
      (show Measurable (fun z : ℝ => |a N * z|) by fun_prop))).aestronglyMeasurable

private lemma coeff_tendsto (b : ℕ → ℝ) {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (fun N : ℕ => coeff (N + 1) b p) atTop (𝓝 0) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hcast : Tendsto (fun N : ℕ => (↑(N + 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hr := tendsto_rpow_neg_atTop (show 0 < ((p : ℝ) - 1) / 2 by linarith)
  simpa only [Function.comp_def, coeff, mul_zero] using (hr.comp hcast).const_mul (b p)

private lemma tail_cutoff_eq (N : ℕ) (b : ℕ → ℝ) (p : ℕ) (hp : 0 < b p) (ε : ℝ) :
    {z : ℝ | ε < |coeff (N + 1) b p * z|} =
    {z : ℝ | ε * ((N : ℝ) + 1) ^ (((p : ℝ) - 1) / 2) / b p < |z|} := by
  have h : (0 : ℝ) < N + 1 := by positivity
  ext z
  simp only [Set.mem_ofPred_eq, coeff, Nat.cast_add, Nat.cast_one, Real.rpow_neg h.le,
    abs_mul, abs_of_pos hp, abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos h _)),
    div_lt_iff₀ hp]
  rw [mul_right_comm, ← div_eq_mul_inv, lt_div_iff₀ (Real.rpow_pos_of_pos h _), mul_comm (b p)]

/-- Proposition 2.11(i). Count only the incident entries, and take the limit
with the second-moment density as the dominating function. -/
public theorem prop_2_11_i_proof (P : Finset ℕ) (hP : ∀ p ∈ P, Even p ∧ 2 ≤ p) (b : ℕ → ℝ)
    (hb : ∀ p, 0 ≤ b p) (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀]
    (hν2 : Integrable (fun y => y ^ 2) ν₀) (ε : ℝ) (hε : 0 < ε) :
    (∀ N : ℕ,
      (∑ k : Coupling (N + 1) P, if IsIncident k then coeff (N + 1) b k.1 ^ 2 *
          ∫ y, Set.indicator {z : ℝ | ε < |coeff (N + 1) b k.1 * z|} (fun z => z ^ 2) y ∂ν₀
          else 0)
        ≤ ∑ p ∈ P, if 0 < b p then (p : ℝ) * b p ^ 2 *
            ∫ y, Set.indicator {z : ℝ | ε * ((N : ℝ) + 1) ^ (((p : ℝ) - 1) / 2) / b p < |z|}
              (fun z => z ^ 2) y ∂ν₀
            else 0) ∧
    Filter.Tendsto
      (fun N : ℕ => ∑ k : Coupling (N + 1) P, if IsIncident k then coeff (N + 1) b k.1 ^ 2 *
          ∫ y, Set.indicator {z : ℝ | ε < |coeff (N + 1) b k.1 * z|} (fun z => z ^ 2) y ∂ν₀
          else 0)
      Filter.atTop (nhds 0) := by
  let T (N p : ℕ) := ∫ y, Set.indicator {z : ℝ | ε < |coeff (N + 1) b p * z|}
    (fun z => z ^ 2) y ∂ν₀
  have ht (N p : ℕ) : 0 ≤ T N p := square_tail_nonneg _ _
  let w (N p : ℕ) := coeff (N + 1) b p ^ 2 * T N p
  have hw (N p : ℕ) : 0 ≤ w N p := mul_nonneg (sq_nonneg _) (ht N p)
  have hbound (N : ℕ) :
      (∑ k : Coupling (N + 1) P, if IsIncident k then w N k.1 else 0) ≤
        ∑ p ∈ P, (p : ℝ) * (b p ^ 2 * T N p) := by
    refine incident_weight_bound (w N) (hw N) (fun p => b p ^ 2 * T N p) fun p _ => ?_
    dsimp only [w]
    rw [← mul_assoc, coeff_sq_term (Nat.succ_pos N), mul_assoc]
  constructor
  · intro N
    refine (hbound N).trans_eq (Finset.sum_congr rfl fun p _ => ?_)
    rcases (hb p).eq_or_lt with hp | hp
    · simp [← hp]
    · rw [ite_eq_left hp, mul_assoc]
      unfold T
      rw [tail_cutoff_eq N b p hp]
  · refine squeeze_zero (fun N => Finset.sum_nonneg fun k _ => ?_) hbound ?_
    · split
      · exact hw N _
      · exact le_rfl
    · have htend (p : ℕ) (hp : p ∈ P) :
          Tendsto (fun N => (p : ℝ) * (b p ^ 2 * T N p)) atTop (𝓝 0) := by
        have hlim := square_tail_tendsto ν₀ hν2 _ (coeff_tendsto b (hP p hp).2) ε hε
        simpa only [T, mul_zero] using (hlim.const_mul (b p ^ 2)).const_mul (p : ℝ)
      simpa using tendsto_finsetSum P htend

end SpinGlassUniv
