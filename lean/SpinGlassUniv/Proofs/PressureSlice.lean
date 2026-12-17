-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassUniv.Defs.Couplings
public import SpinGlassUniv.Defs.Gibbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrability and coordinate sections of the constrained pressure
-/

open MeasureTheory

namespace SpinGlassUniv

private lemma abs_log_sum_exp {Ω : Type*} (S : Finset Ω) (hS : S.Nonempty) (f : Ω → ℝ) :
    |Real.log (∑ i ∈ S, Real.exp (f i))| ≤ |Real.log S.card| + ∑ i ∈ S, |f i| := by
  let A := ∑ i ∈ S, |f i|
  have hA (i : Ω) (hi : i ∈ S) : |f i| ≤ A :=
    Finset.single_le_sum (f := fun j => |f j|) (fun j _ => abs_nonneg _) hi
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hz : 0 < ∑ i ∈ S, Real.exp (f i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) hS
  rw [abs_le]
  constructor
  · obtain ⟨i, hi⟩ := hS
    have hlow := Real.log_le_log (Real.exp_pos (f i))
      (Finset.single_le_sum (s := S) (f := fun j => Real.exp (f j))
        (fun j _ => (Real.exp_pos _).le) hi)
    rw [Real.log_exp] at hlow
    exact le_trans (by linarith only [abs_nonneg (Real.log S.card),
      (neg_le_abs (f i)).trans (hA i hi)]) hlow
  · have hu : (∑ i ∈ S, Real.exp (f i)) ≤ S.card * Real.exp A := by
      simpa only [nsmul_eq_mul] using
        S.sum_le_card_nsmul (fun i => Real.exp (f i)) (Real.exp A)
          (fun i hi => Real.exp_le_exp.mpr ((le_abs_self _).trans (hA i hi)))
    apply le_trans (Real.log_le_log hz hu)
    rw [Real.log_mul hpos.ne' (Real.exp_pos A).ne', Real.log_exp]
    exact add_le_add_left (le_abs_self _) _

variable {N d : ℕ} {P : Finset ℕ}

private lemma integrable_hamiltonian (b : ℕ → ℝ) (μ : Coupling N P → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)] (hi : ∀ k, Integrable id (μ k))
    (σ : Fin N → Bool) :
    Integrable (fun x => hamiltonian N P b x σ) (Measure.pi μ) := by
  unfold hamiltonian
  refine integrable_finsetSum _ fun k _ => ?_
  have h : Integrable (fun x : Coupling N P → ℝ => x k) (Measure.pi μ) :=
    (measurePreserving_eval μ k).integrable_comp_of_integrable (hi k)
  exact (h.const_mul _).mul_const _

/-- Each hybrid product of integrable coordinates gives an integrable pressure,
even when the coupling laws lack exponential moments. -/
public lemma integrable_pressure (b : ℕ → ℝ) (β : Fin d → ℝ) (h : ℝ)
    (C : Finset (Fin d → Fin N → Bool)) (hC : C.Nonempty) (Ψ : (Fin d → Fin N → Bool) → ℝ)
    (μ : Coupling N P → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)]
    (hi : ∀ k, Integrable id (μ k)) :
    Integrable (constrainedPressure N P b d β h C Ψ) (Measure.pi μ) := by
  let E (σ : Fin d → Fin N → Bool) (x : Coupling N P → ℝ) :=
    (∑ l, (β l * hamiltonian N P b x (σ l) + h * ∑ i, spin (σ l i))) + Ψ σ
  have he (σ : Fin d → Fin N → Bool) : Integrable (E σ) (Measure.pi μ) := by
    unfold E
    refine Integrable.add ?_ (integrable_const _)
    refine integrable_finsetSum _ fun l _ => ?_
    exact ((integrable_hamiltonian b μ hi (σ l)).const_mul _).add (integrable_const _)
  have hbound : Integrable (fun x => |Real.log C.card| + ∑ σ ∈ C, |E σ x|) (Measure.pi μ) :=
    (integrable_const _).add (integrable_finsetSum C fun σ _ => (he σ).abs)
  have hmeas : Measurable (fun x => Real.log (∑ σ ∈ C, Real.exp (E σ x))) := by
    unfold E hamiltonian
    fun_prop
  exact (hbound.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact abs_log_sum_exp C hC (fun σ => E σ x))).const_mul (1 / (N : ℝ))

private lemma hamiltonian_update (b : ℕ → ℝ) (x : Coupling N P → ℝ)
    (k : Coupling N P) (σ : Fin N → Bool) (y : ℝ) :
    hamiltonian N P b (Function.update x k y) σ =
      hamiltonian N P b (Function.update x k 0) σ + coeff N b k.1 * y * spinProd σ k.2 := by
  unfold hamiltonian
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
      ← Finset.sum_erase_add _ (fun j : Coupling N P =>
        coeff N b j.1 * Function.update x k 0 j * spinProd σ j.2) (Finset.mem_univ k)]
  simp only [Function.update_self, mul_zero, zero_mul, add_zero]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma abs_spinProd (σ : Fin N → Bool) {p : ℕ} (I : Fin p → Fin N) :
    |spinProd σ I| = 1 := by
  have hspin (a : Bool) : |spin a| = 1 := by cases a <;> simp [spin]
  simp [spinProd, Finset.abs_prod, hspin]

/-- Statistic inserted by changing one effective coordinate. -/
public lemma abs_replica_statistic (βbar : ℝ) (β : Fin d → ℝ)
    (hβ : ∀ l, 0 ≤ β l ∧ β l ≤ βbar) (σ : Fin d → Fin N → Bool) (k : Coupling N P) :
    |∑ l, β l * spinProd (σ l) k.2| ≤ d * βbar := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _l : Fin d, βbar := by
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul, abs_spinProd, mul_one, abs_of_nonneg (hβ l).1]
      exact (hβ l).2
    _ = _ := by simp

/-- Separate a single coordinate from the remaining couplings. -/
public lemma replicaExponent_update (b : ℕ → ℝ) (β : Fin d → ℝ) (h : ℝ)
    (x : Coupling N P → ℝ) (k : Coupling N P) (σ : Fin d → Fin N → Bool) (y : ℝ) :
    replicaExponent N P b d β h (Function.update x k y) σ =
      replicaExponent N P b d β h (Function.update x k 0) σ +
        coeff N b k.1 * y * ∑ l, β l * spinProd (σ l) k.2 := by
  unfold replicaExponent
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hamiltonian_update]
  ring

/-- At a fixed background, all dependence on one coupling goes through one
logarithmic tilt. Its statistic has absolute value at most `d βbar`. -/
public lemma pressure_slice (b : ℕ → ℝ) (βbar : ℝ) (β : Fin d → ℝ)
    (hβ : ∀ l, 0 ≤ β l ∧ β l ≤ βbar) (h : ℝ)
    (C : Finset (Fin d → Fin N → Bool)) (hC : C.Nonempty) (Ψ : (Fin d → Fin N → Bool) → ℝ)
    (k : Coupling N P) (x : Coupling N P → ℝ) :
    ∃ μ s : C → ℝ, (∀ σ, 0 ≤ μ σ) ∧ 0 < ∑ σ, μ σ ∧ (∀ σ, |s σ| ≤ d * βbar) ∧
      ∀ y, constrainedPressure N P b d β h C Ψ (Function.update x k y) =
        (1 / (N : ℝ)) * logTiltMass μ s (coeff N b k.1 * y) := by
  let E (σ : Fin d → Fin N → Bool) (z : Coupling N P → ℝ) :=
    (∑ l, (β l * hamiltonian N P b z (σ l) + h * ∑ i, spin (σ l i))) + Ψ σ
  let μ (σ : C) := Real.exp (E σ (Function.update x k 0))
  let s (σ : C) := ∑ l, β l * spinProd (σ.val l) k.2
  refine ⟨μ, s, fun σ => (Real.exp_pos _).le, ?_, ?_, ?_⟩
  · have : Nonempty C := hC.to_subtype
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  · exact fun σ => abs_replica_statistic (P := P) (N := N) βbar β hβ σ.val k
  · intro y
    change (1 / (N : ℝ)) * Real.log (∑ σ ∈ C, Real.exp (E σ (Function.update x k y))) = _
    rw [← Finset.sum_coe_sort C (fun σ => Real.exp (E σ (Function.update x k y)))]
    unfold logTiltMass tiltMass
    congr 2
    refine Finset.sum_congr rfl fun σ _ => ?_
    change Real.exp (replicaExponent N P b d β h (Function.update x k y) σ.val + Ψ σ.val) =
      Real.exp (replicaExponent N P b d β h (Function.update x k 0) σ.val + Ψ σ.val) *
        Real.exp (coeff N b k.1 * y * s σ)
    rw [replicaExponent_update, ← Real.exp_add, add_right_comm]

end SpinGlassUniv
