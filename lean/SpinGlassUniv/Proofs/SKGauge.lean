-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassUniv.Defs.SK
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Gauge steps of Theorem 7.1 for the zero-field SK log partition function

* Row reversal: flipping the spin at site `k` is a bijection of configurations that turns the energy
  of `flipRow k X` into the energy of `X`, so `L_N` is unchanged.
* Restoring a row: pairing `σ` with its flip at `k`, the two full energies average to the energy
  with row `k` zeroed, and `e^u + e^v ≥ 2 e^{(u+v)/2}`, so `L_N` can only increase.
* One coordinate change: the energies differ by at most `|β t / √N|` configuration-wise, hence so do
  the log-sum-exps.
-/

@[expose] public section

namespace SpinGlassUniv

/-- Flip the spin at site `k`. -/
def flipAt {N : ℕ} (k : Fin N) (σ : Fin N → Bool) : Fin N → Bool :=
  fun i => if i = k then !σ i else σ i

theorem flipAt_involutive {N : ℕ} (k : Fin N) : Function.Involutive (flipAt k) := by
  intro σ
  funext i
  by_cases hi : i = k <;> simp [flipAt, hi]

theorem spin_not (b : Bool) : spin (!b) = -spin b := by
  cases b <;> simp [spin]

theorem spin_flipAt {N : ℕ} (k : Fin N) (σ : Fin N → Bool) (i : Fin N) :
    spin (flipAt k σ i) = if i = k then -spin (σ i) else spin (σ i) := by
  by_cases hi : i = k <;> simp [flipAt, hi, spin_not]

theorem spin_mul_self (b : Bool) : spin b * spin b = 1 := by
  cases b <;> simp [spin]

theorem abs_spin (b : Bool) : |spin b| = 1 := by
  cases b <;> simp [spin]

/-! ## Row reversal -/

theorem skEnergy_flipRow {N : ℕ} (β : ℝ) (X : Fin N → Fin N → ℝ) (k : Fin N)
    (σ : Fin N → Bool) : skEnergy β (flipRow k X) σ = skEnergy β X (flipAt k σ) := by
  unfold skEnergy
  congr 1
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hij : i < j
  · have hne : i ≠ j := ne_of_lt hij
    simp only [hij, ↓reduceIte, flipRow, spin_flipAt]
    by_cases hi : i = k
    · have hj : j ≠ k := fun hj => hne (hi.trans hj.symm)
      simp [hi, hj]
    · by_cases hj : j = k
      · simp [hi, hj]
      · simp [hi, hj]
  · simp [hij]

theorem thm_7_1_row_reversal_proof {N : ℕ} (β : ℝ) (X : Fin N → Fin N → ℝ) (k : Fin N) :
    skLogZ β (flipRow k X) = skLogZ β X := by
  unfold skLogZ
  congr 1
  simp only [skEnergy_flipRow]
  exact Equiv.sum_comp (flipAt_involutive k).toPerm (fun σ => Real.exp (skEnergy β X σ))

/-! ## Restoring a row increases `L_N` -/

theorem skEnergy_add_flipAt {N : ℕ} (β : ℝ) (X : Fin N → Fin N → ℝ) (k : Fin N)
    (σ : Fin N → Bool) :
    skEnergy β X σ + skEnergy β X (flipAt k σ) = 2 * skEnergy β (zeroRow k X) σ := by
  unfold skEnergy
  have hS : ((∑ i, ∑ j, if i < j then X i j * spin (σ i) * spin (σ j) else 0)
      + ∑ i, ∑ j, if i < j then X i j * spin (flipAt k σ i) * spin (flipAt k σ j) else 0)
      = 2 * ∑ i, ∑ j, if i < j then zeroRow k X i j * spin (σ i) * spin (σ j) else 0 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hij : i < j
    · have hne : i ≠ j := ne_of_lt hij
      simp only [hij, ↓reduceIte, zeroRow, spin_flipAt]
      by_cases hi : i = k
      · have hj : j ≠ k := fun hj => hne (hi.trans hj.symm)
        simp [hi, hj]
      · by_cases hj : j = k
        · simp [hi, hj]
        · simp [hi, hj]
          ring
    · simp [hij]
  rw [← mul_add, hS]
  ring

/-- `e^u + e^v ≥ 2 e^{(u+v)/2}`. -/
theorem two_exp_mid_le (u v : ℝ) : 2 * Real.exp ((u + v) / 2) ≤ Real.exp u + Real.exp v := by
  set m := (u + v) / 2
  set h := u - m
  have hu : u = m + h := by simp [h]
  have hv : v = m + -h := by simp [h, m]; ring
  rw [hu, hv, Real.exp_add, Real.exp_add]
  have h1 := Real.add_one_le_exp h
  have h2 := Real.add_one_le_exp (-h)
  have hm := Real.exp_pos m
  nlinarith

theorem sum_exp_pos {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    0 < ∑ x, Real.exp (f x) :=
  Finset.sum_pos (fun x _ => Real.exp_pos (f x)) Finset.univ_nonempty

theorem thm_7_1_restore_increases_proof {N : ℕ} (β : ℝ) (X : Fin N → Fin N → ℝ) (k : Fin N) :
    skLogZ β (zeroRow k X) ≤ skLogZ β X := by
  unfold skLogZ
  apply Real.log_le_log (sum_exp_pos _)
  have hflip : ∑ σ : Fin N → Bool, Real.exp (skEnergy β X (flipAt k σ))
      = ∑ σ : Fin N → Bool, Real.exp (skEnergy β X σ) :=
    Equiv.sum_comp (flipAt_involutive k).toPerm (fun σ => Real.exp (skEnergy β X σ))
  have hpair : ∀ σ : Fin N → Bool, 2 * Real.exp (skEnergy β (zeroRow k X) σ)
      ≤ Real.exp (skEnergy β X σ) + Real.exp (skEnergy β X (flipAt k σ)) := by
    intro σ
    have hmid : skEnergy β (zeroRow k X) σ
        = (skEnergy β X σ + skEnergy β X (flipAt k σ)) / 2 := by
      rw [skEnergy_add_flipAt]; ring
    rw [hmid]
    exact two_exp_mid_le _ _
  have hsum := Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => hpair σ)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hflip] at hsum
  linarith

/-! ## One coordinate change -/

theorem log_sum_exp_le_of_le {ι : Type*} [Fintype ι] [Nonempty ι] (f g : ι → ℝ) (c : ℝ)
    (hfg : ∀ x, f x ≤ g x + c) :
    Real.log (∑ x, Real.exp (f x)) ≤ Real.log (∑ x, Real.exp (g x)) + c := by
  have hle : ∑ x, Real.exp (f x) ≤ Real.exp c * ∑ x, Real.exp (g x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun x _ => ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hfg x])
  calc Real.log (∑ x, Real.exp (f x))
      ≤ Real.log (Real.exp c * ∑ x, Real.exp (g x)) := Real.log_le_log (sum_exp_pos f) hle
    _ = Real.log (∑ x, Real.exp (g x)) + c := by
      rw [Real.log_mul (Real.exp_pos c).ne' (sum_exp_pos g).ne', Real.log_exp, add_comm]

theorem skEnergy_bumpEntry_sub {N : ℕ} (β : ℝ) (X : Fin N → Fin N → ℝ) (i j : Fin N) (t : ℝ)
    (σ : Fin N → Bool) :
    skEnergy β (bumpEntry i j t X) σ - skEnergy β X σ
      = β / Real.sqrt N * (if i < j then t * spin (σ i) * spin (σ j) else 0) := by
  unfold skEnergy
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  have hterm : ∀ a c : Fin N,
      ((if a < c then bumpEntry i j t X a c * spin (σ a) * spin (σ c) else 0)
        - (if a < c then X a c * spin (σ a) * spin (σ c) else 0))
      = if i = a then (if j = c then (if i < j then t * spin (σ i) * spin (σ j) else 0) else 0)
        else 0 := by
    intro a c
    by_cases hia : i = a
    · by_cases hjc : j = c
      · subst hia hjc
        by_cases hij : i < j
        · simp [hij, bumpEntry]
          ring
        · simp [hij]
      · subst hia
        have hcj : c ≠ j := fun h => hjc h.symm
        by_cases hac : i < c <;> simp [hac, bumpEntry, hcj, hjc]
    · have : ¬ (a = i ∧ c = j) := fun h => hia h.1.symm
      by_cases hac : a < c <;> simp [hac, bumpEntry, this, hia]
  simp_rw [← Finset.sum_sub_distrib, hterm]
  simp

theorem skEnergy_bumpEntry_abs_sub_le {N : ℕ} (β : ℝ) (X : Fin N → Fin N → ℝ) (i j : Fin N)
    (t : ℝ) (σ : Fin N → Bool) :
    |skEnergy β (bumpEntry i j t X) σ - skEnergy β X σ| ≤ |β * t / Real.sqrt N| := by
  rw [skEnergy_bumpEntry_sub]
  have hg : |(if i < j then t * spin (σ i) * spin (σ j) else 0)| ≤ |t| := by
    by_cases hij : i < j
    · simp [hij, abs_mul, abs_spin]
    · simp [hij]
  calc |β / Real.sqrt N * (if i < j then t * spin (σ i) * spin (σ j) else 0)|
      = |β / Real.sqrt N| * |(if i < j then t * spin (σ i) * spin (σ j) else 0)| := abs_mul _ _
    _ ≤ |β / Real.sqrt N| * |t| := mul_le_mul_of_nonneg_left hg (abs_nonneg _)
    _ = |β * t / Real.sqrt N| := by rw [← abs_mul, div_mul_eq_mul_div]

theorem thm_7_1_one_coordinate_change_proof {N : ℕ} (β : ℝ) (X : Fin N → Fin N → ℝ) (i j : Fin N)
    (t : ℝ) :
    |skLogZ β (bumpEntry i j t X) - skLogZ β X| ≤ |β * t / Real.sqrt N| := by
  unfold skLogZ
  have hb := fun σ => skEnergy_bumpEntry_abs_sub_le β X i j t σ
  rw [abs_sub_le_iff]
  constructor
  · have := log_sum_exp_le_of_le (fun σ => skEnergy β (bumpEntry i j t X) σ)
      (fun σ => skEnergy β X σ) |β * t / Real.sqrt N|
      (fun σ => by linarith [(abs_sub_le_iff.mp (hb σ)).1])
    linarith
  · have := log_sum_exp_le_of_le (fun σ => skEnergy β X σ)
      (fun σ => skEnergy β (bumpEntry i j t X) σ) |β * t / Real.sqrt N|
      (fun σ => by linarith [(abs_sub_le_iff.mp (hb σ)).2])
    linarith

end SpinGlassUniv
