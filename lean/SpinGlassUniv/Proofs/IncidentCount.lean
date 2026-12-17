-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassUniv.Proofs.Counting
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Positivity

/-!
# Counting incident interactions

We count a tuple once per distinct site that it contains. Averaging over all
sites gives the factor `p / N`, including tuples with repeated entries.
-/

namespace SpinGlassUniv

variable {N : ℕ} {P : Finset ℕ}

/-- A tuple of order `p` hits at most `p` distinct sites. -/
private lemma tuple_hits (p : ℕ) (I : Fin p → Fin N) (c : ℝ) (hc : 0 ≤ c) :
    (∑ j, if ∃ m, I m = j then c else 0) ≤ (p : ℝ) * c := by
  have he : Finset.univ.filter (fun j => ∃ m, I m = j) = Finset.univ.image I := by
    ext j
    simp
  rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hc
  exact_mod_cast Finset.card_image_le.trans_eq (by simp : (Finset.univ : Finset (Fin p)).card = p)

/-- A single-site average works even with weights that depend on the tuple. -/
public lemma total_incident_le (w : Coupling N P → ℝ) (hw : ∀ k, 0 ≤ w k) :
    (∑ j : Fin N, ∑ k : Coupling N P, if ∃ m, k.2 m = j then w k else 0)
      ≤ ∑ k : Coupling N P, (k.1.val : ℝ) * w k := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun k _ => tuple_hits _ k.2 _ (hw k)

/-- When the weights depend only on the order, all sites have the same sum. -/
private lemma incident_symm (w : ℕ → ℝ) (i j : Fin N) :
    (∑ k : Coupling N P, if ∃ m, k.2 m = i then w k.1 else 0) =
      ∑ k : Coupling N P, if ∃ m, k.2 m = j then w k.1 else 0 := by
  let e := Equiv.swap i j
  let E : Coupling N P ≃ Coupling N P :=
    Equiv.sigmaCongrRight (fun p => Equiv.arrowCongr (Equiv.refl (Fin p.val)) e)
  refine Fintype.sum_equiv E _ _ fun k => ?_
  have he (m : Fin k.1.val) : e (k.2 m) = j ↔ k.2 m = i := by
    simpa only [e, Equiv.swap_apply_left] using (e.injective.eq_iff (a := k.2 m) (b := i))
  change (if ∃ m, k.2 m = i then w k.1 else 0) =
    if ∃ m, e (k.2 m) = j then w k.1 else 0
  simp only [he]

public lemma incident_weight_bound (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (r : ℕ → ℝ)
    (hr : ∀ p ∈ P, ((↑(N + 1) : ℝ) ^ p) * w p ≤ (↑(N + 1) : ℝ) * r p) :
    (∑ k : Coupling (N + 1) P, if IsIncident k then w k.1 else 0) ≤
      ∑ p ∈ P, (p : ℝ) * r p := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < ↑(N + 1) by positivity)
  calc
    _ = ∑ j : Fin (N + 1), ∑ k : Coupling (N + 1) P,
        if ∃ m, k.2 m = j then w k.1 else 0 := by
      simp_rw [incident_symm (P := P) w _ (Fin.last N)]
      simp [IsIncident]
    _ ≤ ∑ k : Coupling (N + 1) P, (k.1.val : ℝ) * w k.1 :=
      total_incident_le (fun k => w k.1) (fun k => hw _)
    _ ≤ _ := by
      rw [sum_coupling_fst (fun p => (p : ℝ) * w p), Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [mul_left_comm, mul_left_comm (↑(N + 1) : ℝ) (p : ℝ) (r p)]
      exact mul_le_mul_of_nonneg_left (hr p hp) (Nat.cast_nonneg _)

/-- Squared and cubed coefficients summed over just the incident couplings. -/
public lemma incident_coeff_bounds (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p)
    (b : ℕ → ℝ) (hb : ∀ p, 0 ≤ b p) :
    (∑ k ∈ Finset.univ.filter (@IsIncident N P), coeff (N + 1) b k.1 ^ 2) ≤
      (∑ p ∈ P, (p : ℝ) * b p ^ 2) ∧
    (∑ k ∈ Finset.univ.filter (@IsIncident N P), coeff (N + 1) b k.1 ^ 3) ≤
      ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ∑ p ∈ P, (p : ℝ) * b p ^ 3 := by
  rw [Finset.sum_filter, Finset.sum_filter]
  constructor
  · exact incident_weight_bound (fun p => coeff (N + 1) b p ^ 2)
      (fun _ => sq_nonneg _) (fun p => b p ^ 2)
      (fun p _ => (coeff_sq_term (Nat.succ_pos N) b p).le)
  · have hw (p : ℕ) : 0 ≤ coeff (N + 1) b p ^ 3 :=
      pow_nonneg (mul_nonneg (hb p) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) _
    refine (incident_weight_bound (fun p => coeff (N + 1) b p ^ 3) hw
      (fun p => (↑(N + 1) : ℝ) ^ (-(1 / 2 : ℝ)) * b p ^ 3) ?_).trans_eq ?_
    · intro p hp
      rw [coeff_cube_term (Nat.succ_pos N) b p]
      exact mul_le_mul_of_nonneg_left
        (cube_term_le (Nat.succ_pos N) (hP p hp) (hb p)) (Nat.cast_nonneg _)
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by push_cast; ring

end SpinGlassUniv
