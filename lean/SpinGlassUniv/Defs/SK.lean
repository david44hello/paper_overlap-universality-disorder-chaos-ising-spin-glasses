-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi

/-!
# The zero-field Sherrington–Kirkpatrick log partition function

The objects of Section 7 of the paper: conventional unordered SK with zero external field and
counting measure. Ising configurations are `σ : Fin N → Bool` with spin value `spin true = 1`,
`spin false = -1`. The couplings are a matrix `X`, of which only the entries `X i j` with `i < j`
are used. The energy is `β N^{-1/2} ∑_{i<j} X_{ij} σ_i σ_j` and
`L_N = log ∑_σ exp(β N^{-1/2} ∑_{i<j} X_{ij} σ_i σ_j)`.
-/

@[expose] public section

namespace SpinGlassUniv

/-- The Ising spin value of a Boolean: `true ↦ 1`, `false ↦ -1`. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- The zero-field SK energy `β N^{-1/2} ∑_{i<j} X_{ij} σ_i σ_j`. -/
noncomputable def skEnergy {N : ℕ} (β : ℝ) (X : Fin N → Fin N → ℝ) (σ : Fin N → Bool) : ℝ :=
  β / Real.sqrt N * ∑ i, ∑ j, if i < j then X i j * spin (σ i) * spin (σ j) else 0

/-- The log partition function `L_N` with counting measure and zero external field. -/
noncomputable def skLogZ {N : ℕ} (β : ℝ) (X : Fin N → Fin N → ℝ) : ℝ :=
  Real.log (∑ σ : Fin N → Bool, Real.exp (skEnergy β X σ))

/-- Reverse every coupling incident to site `k`. -/
def flipRow {N : ℕ} (k : Fin N) (X : Fin N → Fin N → ℝ) : Fin N → Fin N → ℝ :=
  fun i j => if i = k ∨ j = k then -X i j else X i j

/-- Set every coupling incident to site `k` to zero. -/
def zeroRow {N : ℕ} (k : Fin N) (X : Fin N → Fin N → ℝ) : Fin N → Fin N → ℝ :=
  fun i j => if i = k ∨ j = k then 0 else X i j

/-- Replace the couplings incident to site `k` by a row `y`: the entry of the pair `{k, c}` becomes
`y c`; the other entries are those of `X`. -/
def setRow {N : ℕ} (k : Fin N) (y : Fin N → ℝ) (X : Fin N → Fin N → ℝ) : Fin N → Fin N → ℝ :=
  fun i j => if i = k then y j else if j = k then y i else X i j

/-- Add `t` to the single coupling entry `(i, j)`. -/
def bumpEntry {N : ℕ} (i j : Fin N) (t : ℝ) (X : Fin N → Fin N → ℝ) : Fin N → Fin N → ℝ :=
  fun a c => if a = i ∧ c = j then X a c + t else X a c

end SpinGlassUniv
