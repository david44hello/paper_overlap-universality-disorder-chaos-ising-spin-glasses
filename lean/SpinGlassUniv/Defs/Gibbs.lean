-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field

/-!
# Tilted averages on a finite set

The objects of Lemma 2.4 of the paper. `Ω` is finite, `μ` is a positive measure on `Ω` given by its
weights, `s : Ω → [-B, B]`, and `μ_x(dy) = e^{x s(y)} μ(dy) / μ(e^{x s})`. For `F : Ω → ℝ` the paper
puts `φ(x) = μ_x(F)` and `ψ(x) = log μ(e^{x s})`.
-/

@[expose] public section

namespace SpinGlassUniv

variable {Ω : Type*} [Fintype Ω]

/-- The total tilted mass `μ(e^{x s}) = ∑_y μ(y) e^{x s(y)}`. -/
noncomputable def tiltMass (μ s : Ω → ℝ) (x : ℝ) : ℝ :=
  ∑ y, μ y * Real.exp (x * s y)

/-- `ψ(x) = log μ(e^{x s})`. -/
noncomputable def logTiltMass (μ s : Ω → ℝ) (x : ℝ) : ℝ :=
  Real.log (tiltMass μ s x)

/-- `φ(x) = μ_x(F) = μ(F e^{x s}) / μ(e^{x s})`, the average of `F` under the tilted measure `μ_x`. -/
noncomputable def tiltAvg (μ s F : Ω → ℝ) (x : ℝ) : ℝ :=
  (∑ y, μ y * Real.exp (x * s y) * F y) / tiltMass μ s x

end SpinGlassUniv
