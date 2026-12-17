-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassUniv.Defs.Couplings
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Counting identities for the coupling coefficients (paper equation (1))

A sum over couplings `k = (p, I)` of a function of the order `p` splits as `∑_{p ∈ P} N^p (⋯)`,
since there are `N^p` index tuples of order `p`. With `a_{p,N} = b_p N^{-(p-1)/2}` this gives
`N^{-1} ∑_k a_k^2 = ∑_p b_p^2` and `N^{-1} ∑_k a_k^3 = ∑_p b_p^3 N^{-(p-1)/2} ≤ N^{-1/2} ∑_p b_p^3`.
-/

@[expose] public section

namespace SpinGlassUniv

/-- A sum over couplings of a function of the order splits by order with multiplicity `N^p`. -/
theorem sum_coupling_fst {N : ℕ} {P : Finset ℕ} (f : ℕ → ℝ) :
    ∑ k : Coupling N P, f k.1 = ∑ p ∈ P, (N : ℝ) ^ p * f p := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  exact Finset.sum_coe_sort P (fun p => (N : ℝ) ^ p * f p)

/-- `N^p (N^{-(p-1)/2})^2 = N` for `N > 0`. -/
theorem natPow_mul_rpow_sq {N : ℕ} (hN : 0 < N) (p : ℕ) :
    (N : ℝ) ^ p * ((N : ℝ) ^ (-(((p : ℝ) - 1) / 2))) ^ 2 = N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : ((N : ℝ) ^ (-(((p : ℝ) - 1) / 2))) ^ 2 = (N : ℝ) ^ (-((p : ℝ) - 1)) := by
    rw [sq, ← Real.rpow_add hNpos]
    congr 1
    ring
  have hexp : (p : ℝ) + -((p : ℝ) - 1) = 1 := by ring
  rw [hsq, ← Real.rpow_natCast, ← Real.rpow_add hNpos, hexp, Real.rpow_one]

/-- The second-moment term of one order: `N^{-1} N^p a_{p,N}^2 = b_p^2`. -/
theorem coeff_sq_term {N : ℕ} (hN : 0 < N) (b : ℕ → ℝ) (p : ℕ) :
    (N : ℝ) ^ p * coeff N b p ^ 2 = N * b p ^ 2 := by
  have key := natPow_mul_rpow_sq hN p
  unfold coeff
  linear_combination b p ^ 2 * key

/-- The third-moment term of one order: `N^p a_{p,N}^3 = N b_p^3 N^{-(p-1)/2}`. -/
theorem coeff_cube_term {N : ℕ} (hN : 0 < N) (b : ℕ → ℝ) (p : ℕ) :
    (N : ℝ) ^ p * coeff N b p ^ 3 = N * (b p ^ 3 * (N : ℝ) ^ (-(((p : ℝ) - 1) / 2))) := by
  have key := natPow_mul_rpow_sq hN p
  unfold coeff
  linear_combination (b p ^ 3 * (N : ℝ) ^ (-(((p : ℝ) - 1) / 2))) * key

/-- `b_p^3 N^{-(p-1)/2} ≤ N^{-1/2} b_p^3` for `p ≥ 2`, `b_p ≥ 0`, `N ≥ 1`. -/
theorem cube_term_le {N : ℕ} (hN : 0 < N) {p : ℕ} (hp : 2 ≤ p) {c : ℝ} (hc : 0 ≤ c) :
    c ^ 3 * (N : ℝ) ^ (-(((p : ℝ) - 1) / 2)) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * c ^ 3 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hexp : -(((p : ℝ) - 1) / 2) ≤ -(1 / 2 : ℝ) := by linarith
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1 hexp) (pow_nonneg hc 3)

theorem eq_1_proof (N : ℕ) (hN : 0 < N) (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p)
    (b : ℕ → ℝ) (hb : ∀ p, 0 ≤ b p) :
    (1 / (N : ℝ)) * ∑ k : Coupling N P, coeff N b k.1 ^ 2 = ∑ p ∈ P, b p ^ 2 ∧
    (1 / (N : ℝ)) * ∑ k : Coupling N P, coeff N b k.1 ^ 3
      = ∑ p ∈ P, b p ^ 3 * (N : ℝ) ^ (-(((p : ℝ) - 1) / 2)) ∧
    ∑ p ∈ P, b p ^ 3 * (N : ℝ) ^ (-(((p : ℝ) - 1) / 2))
      ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ p ∈ P, b p ^ 3 := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_coupling_fst (fun p => coeff N b p ^ 2), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [coeff_sq_term hN b p]
    field_simp
  · rw [sum_coupling_fst (fun p => coeff N b p ^ 3), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [coeff_cube_term hN b p]
    field_simp
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p hp => cube_term_le hN (hP p hp) (hb p))

end SpinGlassUniv
