-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassUniv.Defs.Gibbs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field

/-!
# Lemma 2.4: derivatives of Gibbs averages

Route. Write `Z(x) = tiltMass μ s x > 0` and `A G x = tiltAvg μ s G x = μ_x(G)`.
1. `A G` has derivative `A (G s) - A G · A s` (quotient rule on finite sums of exponentials);
   `log Z` has derivative `A s`.
2. Iterating gives `ψ'', ψ''', φ', φ'', φ'''` as polynomials in the raw tilted moments
   `A(s^k)`, `A(F s^k)`.
3. At a fixed `x`, `μ_x` is a probability vector `w`; the raw-moment polynomials equal the
   centered moments `μ_x(s̃^2)`, `μ_x(s̃^3)`, `μ_x(F s̃)`, `μ_x(F̃ s̃^2)`,
   `μ_x(F̃ s̃^3) - 3 μ_x(F̃ s̃) μ_x(s̃^2)`, which are bounded with `|s̃| ≤ 2B`, `|F̃| ≤ 2M`.
-/

@[expose] public section

namespace SpinGlassUniv

variable {Ω : Type*} [Fintype Ω]

/-! ## Weighted sums against a probability vector -/

theorem wsum_abs_le {w G : Ω → ℝ} {c : ℝ} (hw0 : ∀ y, 0 ≤ w y) (hw1 : ∑ y, w y = 1)
    (hG : ∀ y, |G y| ≤ c) : |∑ y, w y * G y| ≤ c := by
  calc |∑ y, w y * G y| ≤ ∑ y, |w y * G y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, w y * |G y| :=
        Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg (hw0 y)]
    _ ≤ ∑ y, w y * c := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hG y) (hw0 y)
    _ = c := by rw [← Finset.sum_mul, hw1, one_mul]

theorem wsum_le_wsum {w G H : Ω → ℝ} (hw0 : ∀ y, 0 ≤ w y) (hGH : ∀ y, G y ≤ H y) :
    ∑ y, w y * G y ≤ ∑ y, w y * H y :=
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hGH y) (hw0 y)

theorem wsum_abs_sub_le {w G : Ω → ℝ} {c m : ℝ} (hw0 : ∀ y, 0 ≤ w y) (hw1 : ∑ y, w y = 1)
    (hG : ∀ y, |G y| ≤ c) (hm : ∑ y, w y * G y = m) (y : Ω) : |G y - m| ≤ 2 * c := by
  have e0 : |m| ≤ c := hm ▸ wsum_abs_le hw0 hw1 hG
  have e1 := abs_le.mp (hG y)
  have e2 := abs_le.mp e0
  rw [abs_le]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-! ### Centered moments in terms of raw moments -/

section Expand

variable (w s F : Ω → ℝ) (m1 m2 m3 a0 a1 a2 a3 : ℝ) (hw1 : ∑ y, w y = 1)
  (h1 : ∑ y, w y * s y = m1) (h2 : ∑ y, w y * (s y * s y) = m2)
  (h3 : ∑ y, w y * (s y * s y * s y) = m3)
  (g0 : ∑ y, w y * F y = a0) (g1 : ∑ y, w y * (F y * s y) = a1)
  (g2 : ∑ y, w y * (F y * s y * s y) = a2)
  (g3 : ∑ y, w y * (F y * s y * s y * s y) = a3)
include hw1

include h1 h2 in
theorem expand_C2 : ∑ y, w y * (s y - m1) ^ 2 = m2 - m1 * m1 := by
  have e : ∀ y, w y * (s y - m1) ^ 2
      = w y * (s y * s y) - 2 * m1 * (w y * s y) + m1 ^ 2 * w y := fun y => by ring
  rw [Finset.sum_congr rfl fun y _ => e y]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, hw1]
  ring

include h1 h2 h3 in
theorem expand_C3 : ∑ y, w y * (s y - m1) ^ 3 = m3 - 3 * m1 * m2 + 2 * m1 ^ 3 := by
  have e : ∀ y, w y * (s y - m1) ^ 3
      = w y * (s y * s y * s y) - 3 * m1 * (w y * (s y * s y)) + 3 * m1 ^ 2 * (w y * s y)
        - m1 ^ 3 * w y := fun y => by ring
  rw [Finset.sum_congr rfl fun y _ => e y]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h3, hw1]
  ring

omit hw1 in
include g0 g1 in
theorem expand_G1 : ∑ y, w y * (F y * (s y - m1)) = a1 - a0 * m1 := by
  have e : ∀ y, w y * (F y * (s y - m1)) = w y * (F y * s y) - m1 * (w y * F y) :=
    fun y => by ring
  rw [Finset.sum_congr rfl fun y _ => e y]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, g0, g1]
  ring

include h1 g0 g1 in
theorem expand_H1 : ∑ y, w y * ((F y - a0) * (s y - m1)) = a1 - a0 * m1 := by
  have e : ∀ y, w y * ((F y - a0) * (s y - m1))
      = w y * (F y * s y) - m1 * (w y * F y) - a0 * (w y * s y) + a0 * m1 * w y :=
    fun y => by ring
  rw [Finset.sum_congr rfl fun y _ => e y]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, g0, g1, h1, hw1]
  ring

include h1 h2 g0 g1 g2 in
theorem expand_G2 : ∑ y, w y * ((F y - a0) * (s y - m1) ^ 2)
    = a2 - 2 * m1 * a1 + 2 * a0 * m1 ^ 2 - a0 * m2 := by
  have e : ∀ y, w y * ((F y - a0) * (s y - m1) ^ 2)
      = w y * (F y * s y * s y) - 2 * m1 * (w y * (F y * s y)) + m1 ^ 2 * (w y * F y)
        - a0 * (w y * (s y * s y)) + 2 * a0 * m1 * (w y * s y) - a0 * m1 ^ 2 * w y :=
    fun y => by ring
  rw [Finset.sum_congr rfl fun y _ => e y]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, g0, g1, g2,
    h1, h2, hw1]
  ring

include h1 h2 h3 g0 g1 g2 g3 in
theorem expand_G3 : ∑ y, w y * ((F y - a0) * (s y - m1) ^ 3)
    = a3 - 3 * m1 * a2 + 3 * m1 ^ 2 * a1 - 3 * a0 * m1 ^ 3 - a0 * m3 + 3 * a0 * m1 * m2 := by
  have e : ∀ y, w y * ((F y - a0) * (s y - m1) ^ 3)
      = w y * (F y * s y * s y * s y) - 3 * m1 * (w y * (F y * s y * s y))
        + 3 * m1 ^ 2 * (w y * (F y * s y)) - m1 ^ 3 * (w y * F y)
        - a0 * (w y * (s y * s y * s y)) + 3 * a0 * m1 * (w y * (s y * s y))
        - 3 * a0 * m1 ^ 2 * (w y * s y) + a0 * m1 ^ 3 * w y := fun y => by ring
  rw [Finset.sum_congr rfl fun y _ => e y]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, g0, g1, g2,
    g3, h1, h2, h3, hw1]
  ring

end Expand

/-! ### The bounds -/

section Bounds

variable {w s F : Ω → ℝ} {B M m1 m2 m3 a0 a1 a2 a3 : ℝ} (hw0 : ∀ y, 0 ≤ w y)
  (hw1 : ∑ y, w y = 1) (hs : ∀ y, |s y| ≤ B) (hF : ∀ y, |F y| ≤ M)
  (h1 : ∑ y, w y * s y = m1) (h2 : ∑ y, w y * (s y * s y) = m2)
  (h3 : ∑ y, w y * (s y * s y * s y) = m3)
  (g0 : ∑ y, w y * F y = a0) (g1 : ∑ y, w y * (F y * s y) = a1)
  (g2 : ∑ y, w y * (F y * s y * s y) = a2)
  (g3 : ∑ y, w y * (F y * s y * s y * s y) = a3)
include hw0 hw1

include h1 h2 in
theorem var_nonneg : 0 ≤ m2 - m1 * m1 := by
  rw [← expand_C2 w s m1 m2 hw1 h1 h2]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (hw0 y) (sq_nonneg _)

include hs h2 in
theorem var_le : m2 - m1 * m1 ≤ B ^ 2 := by
  have hm2 : m2 ≤ B ^ 2 := by
    rw [← h2]
    calc ∑ y, w y * (s y * s y) ≤ ∑ y, w y * B ^ 2 := wsum_le_wsum hw0 fun y => by
          rw [← abs_mul_abs_self (s y), ← sq]
          exact pow_le_pow_left₀ (abs_nonneg _) (hs y) 2
      _ = B ^ 2 := by rw [← Finset.sum_mul, hw1, one_mul]
  have := mul_self_nonneg m1
  linarith

include hs h1 h2 h3 in
theorem third_cumulant_bound : |m3 - 3 * m1 * m2 + 2 * m1 ^ 3| ≤ 2 * B ^ 3 := by
  have hsm := wsum_abs_sub_le hw0 hw1 hs h1
  have hm1 : |m1| ≤ B := h1 ▸ wsum_abs_le hw0 hw1 hs
  have hB : 0 ≤ B := (abs_nonneg _).trans hm1
  have hC2nn := var_nonneg hw0 hw1 h1 h2
  have hC2le := var_le (m1 := m1) hw0 hw1 hs h2
  rw [← expand_C3 w s m1 m2 m3 hw1 h1 h2 h3]
  have eS : ∑ y, w y * (2 * B * (s y - m1) ^ 2) = 2 * B * (m2 - m1 * m1) := by
    rw [← expand_C2 w s m1 m2 hw1 h1 h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have eS' : ∑ y, w y * (-(2 * B) * (s y - m1) ^ 2) = -(2 * B * (m2 - m1 * m1)) := by
    rw [← eS, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hup : ∑ y, w y * (s y - m1) ^ 3 ≤ ∑ y, w y * (2 * B * (s y - m1) ^ 2) :=
    wsum_le_wsum hw0 fun y => by
      calc (s y - m1) ^ 3 = (s y - m1) * (s y - m1) ^ 2 := by ring
        _ ≤ 2 * B * (s y - m1) ^ 2 :=
          mul_le_mul_of_nonneg_right (abs_le.mp (hsm y)).2 (sq_nonneg _)
  have hlo : ∑ y, w y * (-(2 * B) * (s y - m1) ^ 2) ≤ ∑ y, w y * (s y - m1) ^ 3 :=
    wsum_le_wsum hw0 fun y => by
      calc -(2 * B) * (s y - m1) ^ 2 ≤ (s y - m1) * (s y - m1) ^ 2 :=
            mul_le_mul_of_nonneg_right (abs_le.mp (hsm y)).1 (sq_nonneg _)
        _ = (s y - m1) ^ 3 := by ring
  rw [eS] at hup
  rw [eS'] at hlo
  have hBB : 2 * B * (m2 - m1 * m1) ≤ 2 * B * B ^ 2 :=
    mul_le_mul_of_nonneg_left hC2le (by linarith)
  have e : 2 * B * B ^ 2 = 2 * B ^ 3 := by ring
  rw [abs_le]
  constructor <;> linarith

include hs hF h1 g0 g1 in
theorem first_deriv_bound : |a1 - a0 * m1| ≤ 2 * B * M := by
  have hsm := wsum_abs_sub_le hw0 hw1 hs h1
  have ha0 : |a0| ≤ M := g0 ▸ wsum_abs_le hw0 hw1 hF
  have hM : 0 ≤ M := (abs_nonneg _).trans ha0
  rw [← expand_G1 w s F m1 a0 a1 g0 g1]
  refine wsum_abs_le hw0 hw1 fun y => ?_
  rw [abs_mul]
  calc |F y| * |s y - m1| ≤ M * (2 * B) := mul_le_mul (hF y) (hsm y) (abs_nonneg _) hM
    _ = 2 * B * M := by ring

include hs hF h1 h2 g0 g1 g2 in
theorem second_deriv_bound : |a2 - 2 * m1 * a1 + 2 * a0 * m1 ^ 2 - a0 * m2| ≤ 8 * B ^ 2 * M := by
  have hsm := wsum_abs_sub_le hw0 hw1 hs h1
  have hFa := wsum_abs_sub_le hw0 hw1 hF g0
  have ha0 : |a0| ≤ M := g0 ▸ wsum_abs_le hw0 hw1 hF
  have hM : 0 ≤ M := (abs_nonneg _).trans ha0
  rw [← expand_G2 w s F m1 m2 a0 a1 a2 hw1 h1 h2 g0 g1 g2]
  refine wsum_abs_le hw0 hw1 fun y => ?_
  rw [abs_mul, abs_pow]
  calc |F y - a0| * |s y - m1| ^ 2 ≤ (2 * M) * (2 * B) ^ 2 :=
        mul_le_mul (hFa y) (pow_le_pow_left₀ (abs_nonneg _) (hsm y) 2) (by positivity)
          (by linarith)
    _ = 8 * B ^ 2 * M := by ring

include hs hF h1 h2 h3 g0 g1 g2 g3 in
theorem third_deriv_bound :
    |(a3 - 3 * m1 * a2 + 3 * m1 ^ 2 * a1 - 3 * a0 * m1 ^ 3 - a0 * m3 + 3 * a0 * m1 * m2)
      - 3 * (a1 - a0 * m1) * (m2 - m1 * m1)| ≤ 64 * B ^ 3 * M := by
  have hsm := wsum_abs_sub_le hw0 hw1 hs h1
  have hFa := wsum_abs_sub_le hw0 hw1 hF g0
  have hm1 : |m1| ≤ B := h1 ▸ wsum_abs_le hw0 hw1 hs
  have hB : 0 ≤ B := (abs_nonneg _).trans hm1
  have ha0 : |a0| ≤ M := g0 ▸ wsum_abs_le hw0 hw1 hF
  have hM : 0 ≤ M := (abs_nonneg _).trans ha0
  have hC2nn := var_nonneg hw0 hw1 h1 h2
  have hC2le := var_le (m1 := m1) hw0 hw1 hs h2
  have hG3 : |∑ y, w y * ((F y - a0) * (s y - m1) ^ 3)| ≤ 16 * B ^ 3 * M := by
    refine wsum_abs_le hw0 hw1 fun y => ?_
    rw [abs_mul, abs_pow]
    calc |F y - a0| * |s y - m1| ^ 3 ≤ (2 * M) * (2 * B) ^ 3 :=
          mul_le_mul (hFa y) (pow_le_pow_left₀ (abs_nonneg _) (hsm y) 3) (by positivity)
            (by linarith)
      _ = 16 * B ^ 3 * M := by ring
  have hH1 : |a1 - a0 * m1| ≤ 4 * B * M := by
    rw [← expand_H1 w s F m1 a0 a1 hw1 h1 g0 g1]
    refine wsum_abs_le hw0 hw1 fun y => ?_
    rw [abs_mul]
    calc |F y - a0| * |s y - m1| ≤ (2 * M) * (2 * B) :=
          mul_le_mul (hFa y) (hsm y) (abs_nonneg _) (by linarith)
      _ = 4 * B * M := by ring
  rw [expand_G3 w s F m1 m2 m3 a0 a1 a2 a3 hw1 h1 h2 h3 g0 g1 g2 g3] at hG3
  have hBM : 0 ≤ B ^ 3 * M := mul_nonneg (pow_nonneg hB 3) hM
  have h4BM : 0 ≤ 4 * B * M := mul_nonneg (mul_nonneg (by norm_num) hB) hM
  have hH1' := abs_le.mp hH1
  have hG3' := abs_le.mp hG3
  have hlo : -(4 * B * M) * (m2 - m1 * m1) ≤ (a1 - a0 * m1) * (m2 - m1 * m1) :=
    mul_le_mul_of_nonneg_right hH1'.1 hC2nn
  have hhi : (a1 - a0 * m1) * (m2 - m1 * m1) ≤ (4 * B * M) * (m2 - m1 * m1) :=
    mul_le_mul_of_nonneg_right hH1'.2 hC2nn
  have hcap : (4 * B * M) * (m2 - m1 * m1) ≤ (4 * B * M) * B ^ 2 :=
    mul_le_mul_of_nonneg_left hC2le h4BM
  have e3 : 3 * (a1 - a0 * m1) * (m2 - m1 * m1) = 3 * ((a1 - a0 * m1) * (m2 - m1 * m1)) := by
    ring
  have e4 : (4 * B * M) * B ^ 2 = 4 * (B ^ 3 * M) := by ring
  have e5 : -(4 * B * M) * (m2 - m1 * m1) = -((4 * B * M) * (m2 - m1 * m1)) := by ring
  rw [e3, abs_le]
  constructor <;> linarith [hG3'.1, hG3'.2]

end Bounds

/-! ## Calculus of the tilted averages -/

theorem tiltMass_pos (μ s : Ω → ℝ) (hμ : ∀ y, 0 ≤ μ y) (hμpos : 0 < ∑ y, μ y) (x : ℝ) :
    0 < tiltMass μ s x := by
  obtain ⟨y0, -, hy0⟩ : ∃ y ∈ (Finset.univ : Finset Ω), (0 : ℝ) < μ y := by
    by_contra h
    push Not at h
    have : ∑ y, μ y ≤ 0 := Finset.sum_nonpos h
    linarith
  exact Finset.sum_pos' (fun y _ => mul_nonneg (hμ y) (Real.exp_pos _).le)
    ⟨y0, Finset.mem_univ _, mul_pos hy0 (Real.exp_pos _)⟩

theorem hasDerivAt_tiltNum (μ s G : Ω → ℝ) (x : ℝ) :
    HasDerivAt (fun x => ∑ y, μ y * Real.exp (x * s y) * G y)
      (∑ y, μ y * Real.exp (x * s y) * (G y * s y)) x := by
  have h : ∀ y ∈ (Finset.univ : Finset Ω),
      HasDerivAt (fun x => μ y * Real.exp (x * s y) * G y)
        (μ y * Real.exp (x * s y) * (G y * s y)) x := by
    intro y _
    have h2 := (((hasDerivAt_mul_const (x := x) (s y)).exp).const_mul (μ y)).mul_const (G y)
    convert h2 using 1
    ring
  exact HasDerivAt.fun_sum h

theorem hasDerivAt_tiltMass (μ s : Ω → ℝ) (x : ℝ) :
    HasDerivAt (tiltMass μ s) (∑ y, μ y * Real.exp (x * s y) * s y) x := by
  have h : ∀ y ∈ (Finset.univ : Finset Ω),
      HasDerivAt (fun x => μ y * Real.exp (x * s y)) (μ y * Real.exp (x * s y) * s y) x := by
    intro y _
    have h2 := ((hasDerivAt_mul_const (x := x) (s y)).exp).const_mul (μ y)
    convert h2 using 1
    ring
  exact HasDerivAt.fun_sum h

theorem hasDerivAt_tiltAvg (μ s G : Ω → ℝ) (hμ : ∀ y, 0 ≤ μ y) (hμpos : 0 < ∑ y, μ y)
    (x : ℝ) :
    HasDerivAt (tiltAvg μ s G)
      (tiltAvg μ s (fun y => G y * s y) x - tiltAvg μ s G x * tiltAvg μ s s x) x := by
  have hZ : tiltMass μ s x ≠ 0 := (tiltMass_pos μ s hμ hμpos x).ne'
  have h : HasDerivAt (tiltAvg μ s G) _ x :=
    (hasDerivAt_tiltNum μ s G x).fun_div (hasDerivAt_tiltMass μ s x) hZ
  refine h.congr_deriv ?_
  simp only [tiltAvg]
  field_simp

theorem hasDerivAt_logTiltMass (μ s : Ω → ℝ) (hμ : ∀ y, 0 ≤ μ y) (hμpos : 0 < ∑ y, μ y)
    (x : ℝ) : HasDerivAt (logTiltMass μ s) (tiltAvg μ s s x) x :=
  (hasDerivAt_tiltMass μ s x).log (tiltMass_pos μ s hμ hμpos x).ne'

theorem contDiff_tiltNum (μ s G : Ω → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x => ∑ y, μ y * Real.exp (x * s y) * G y) :=
  ContDiff.sum fun _ _ =>
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.mul contDiff_const))).mul
      contDiff_const

theorem contDiff_tiltMass (μ s : Ω → ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (tiltMass μ s) :=
  ContDiff.sum fun _ _ =>
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.mul contDiff_const))

/-- At a fixed `x`, the tilted measure `μ_x` is a probability vector. -/
theorem tilt_weights (μ s : Ω → ℝ) (hμ : ∀ y, 0 ≤ μ y) (hμpos : 0 < ∑ y, μ y) (x : ℝ) :
    ∃ w : Ω → ℝ, (∀ y, 0 ≤ w y) ∧ ∑ y, w y = 1 ∧
      ∀ G : Ω → ℝ, tiltAvg μ s G x = ∑ y, w y * G y := by
  have hZ := tiltMass_pos μ s hμ hμpos x
  refine ⟨fun y => μ y * Real.exp (x * s y) / tiltMass μ s x, fun y => ?_, ?_, fun G => ?_⟩
  · exact div_nonneg (mul_nonneg (hμ y) (Real.exp_pos _).le) hZ.le
  · rw [← Finset.sum_div]
    exact div_self hZ.ne'
  · simp only [tiltAvg]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by ring

/-! ## Lemma 2.4 -/

theorem lemma_2_4_proof {Ω : Type*} [Fintype Ω] (μ s F : Ω → ℝ) (B M : ℝ)
    (hμ : ∀ y, 0 ≤ μ y) (hμpos : 0 < ∑ y, μ y)
    (hs : ∀ y, |s y| ≤ B) (hF : ∀ y, |F y| ≤ M) (x : ℝ) :
    ContDiff ℝ 3 (logTiltMass μ s) ∧ ContDiff ℝ 3 (tiltAvg μ s F) ∧
    deriv (logTiltMass μ s) x = tiltAvg μ s s x ∧
    0 ≤ iteratedDeriv 2 (logTiltMass μ s) x ∧ iteratedDeriv 2 (logTiltMass μ s) x ≤ B ^ 2 ∧
    |iteratedDeriv 3 (logTiltMass μ s) x| ≤ 2 * B ^ 3 ∧
    |deriv (tiltAvg μ s F) x| ≤ 2 * B * M ∧
    |iteratedDeriv 2 (tiltAvg μ s F) x| ≤ 8 * B ^ 2 * M ∧
    |iteratedDeriv 3 (tiltAvg μ s F) x| ≤ 64 * B ^ 3 * M := by
  have hZ : ∀ x, tiltMass μ s x ≠ 0 := fun x => (tiltMass_pos μ s hμ hμpos x).ne'
  have hA := fun G x => hasDerivAt_tiltAvg μ s G hμ hμpos x
  have dψ : deriv (logTiltMass μ s) = tiltAvg μ s s :=
    funext fun x => (hasDerivAt_logTiltMass μ s hμ hμpos x).deriv
  have dA : ∀ G, deriv (tiltAvg μ s G) = fun x =>
      tiltAvg μ s (fun y => G y * s y) x - tiltAvg μ s G x * tiltAvg μ s s x :=
    fun G => funext fun x => (hA G x).deriv
  have dφ1 : deriv (fun x => tiltAvg μ s (fun y => F y * s y) x
        - tiltAvg μ s F x * tiltAvg μ s s x) = fun x =>
      (tiltAvg μ s (fun y => F y * s y * s y) x
        - tiltAvg μ s (fun y => F y * s y) x * tiltAvg μ s s x)
      - ((tiltAvg μ s (fun y => F y * s y) x - tiltAvg μ s F x * tiltAvg μ s s x)
          * tiltAvg μ s s x
        + tiltAvg μ s F x * (tiltAvg μ s (fun y => s y * s y) x
          - tiltAvg μ s s x * tiltAvg μ s s x)) :=
    funext fun x => ((hA (fun y => F y * s y) x).fun_sub ((hA F x).fun_mul (hA s x))).deriv
  have i2 : ∀ f : ℝ → ℝ, iteratedDeriv 2 f = deriv (deriv f) := fun f => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have i3 : ∀ f : ℝ → ℝ, iteratedDeriv 3 f = deriv (deriv (deriv f)) := fun f => by
    rw [iteratedDeriv_succ, i2]
  obtain ⟨w, hw0, hw1, hAw⟩ := tilt_weights μ s hμ hμpos x
  have h1 := (hAw s).symm
  have h2 := (hAw (fun y => s y * s y)).symm
  have h3 := (hAw (fun y => s y * s y * s y)).symm
  have g0 := (hAw F).symm
  have g1 := (hAw (fun y => F y * s y)).symm
  have g2 := (hAw (fun y => F y * s y * s y)).symm
  have g3 := (hAw (fun y => F y * s y * s y * s y)).symm
  have c1 := var_nonneg hw0 hw1 h1 h2
  have c2 := var_le (m1 := tiltAvg μ s s x) hw0 hw1 hs h2
  have c3 := third_cumulant_bound hw0 hw1 hs h1 h2 h3
  have c4 := first_deriv_bound hw0 hw1 hs hF h1 g0 g1
  have c5 := second_deriv_bound hw0 hw1 hs hF h1 h2 g0 g1 g2
  have c6 := third_deriv_bound hw0 hw1 hs hF h1 h2 h3 g0 g1 g2 g3
  refine ⟨?_, ?_, (hasDerivAt_logTiltMass μ s hμ hμpos x).deriv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_tiltMass μ s).log hZ
  · exact (contDiff_tiltNum μ s F).div (contDiff_tiltMass μ s) hZ
  · rw [i2, dψ, (hA s x).deriv]
    exact c1
  · rw [i2, dψ, (hA s x).deriv]
    exact c2
  · rw [i3, dψ, dA s,
      ((hA (fun y => s y * s y) x).fun_sub ((hA s x).fun_mul (hA s x))).deriv]
    convert c3 using 2
    ring
  · rw [(hA F x).deriv]
    exact c4
  · rw [i2, dA F, ((hA (fun y => F y * s y) x).fun_sub ((hA F x).fun_mul (hA s x))).deriv]
    convert c5 using 2
    ring
  · rw [i3, dA F, dφ1,
      (((hA (fun y => F y * s y * s y) x).fun_sub
          ((hA (fun y => F y * s y) x).fun_mul (hA s x))).fun_sub
        ((((hA (fun y => F y * s y) x).fun_sub ((hA F x).fun_mul (hA s x))).fun_mul
            (hA s x)).fun_add
          ((hA F x).fun_mul ((hA (fun y => s y * s y) x).fun_sub
            ((hA s x).fun_mul (hA s x)))))).deriv]
    convert c6 using 2
    ring

end SpinGlassUniv
