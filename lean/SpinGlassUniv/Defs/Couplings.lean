-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassUniv.Defs.SK
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Finite mixtures of even p-spin couplings

The objects of Section 2 of the paper for a finite mixture: the orders form a finite set `P` of even
positive integers; the values `b_p` for `p ∉ P` are ignored. A coupling is `k = (p, I)` with `p ∈ P` and
`I ∈ [N]^p`; its coefficient is `a_{p,N} = b_p N^{-(p-1)/2}`. The Hamiltonian is
`H^x_N(σ) = ∑_k a_k x_k σ_I`, and the constrained pressure (3) is
`F(b; C, Ψ) = N^{-1} log ∑_{(σ^1,…,σ^d) ∈ C} exp(∑_l [β_l H(σ^l) + h ∑_i σ^l_i] + Ψ(σ^1,…,σ^d))`.

The environment is fixed: the couplings are independent, `x_k` with law `ν_k` of mean zero and
variance one, so the disorder law is the product measure `Measure.pi ν`; the Gaussian disorder is
`Measure.pi (fun _ => gaussianReal 0 1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlassUniv

/-- A coupling `k = (p, I)` with order `p ∈ P` and index tuple `I ∈ [N]^p`. -/
abbrev Coupling (N : ℕ) (P : Finset ℕ) := Σ p : P, (Fin (p : ℕ) → Fin N)

/-- The coefficient `a_{p,N} = b_p N^{-(p-1)/2}`. -/
noncomputable def coeff (N : ℕ) (b : ℕ → ℝ) (p : ℕ) : ℝ :=
  b p * (N : ℝ) ^ (-(((p : ℝ) - 1) / 2))

/-- The spin product `σ_I = σ_{i_1} ⋯ σ_{i_p}`. -/
noncomputable def spinProd {N p : ℕ} (σ : Fin N → Bool) (I : Fin p → Fin N) : ℝ :=
  ∏ m, spin (σ (I m))

/-- The Hamiltonian `H^x_N(σ) = ∑_k a_k x_k σ_I` of a finite mixture. -/
noncomputable def hamiltonian (N : ℕ) (P : Finset ℕ) (b : ℕ → ℝ) (x : Coupling N P → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  ∑ k : Coupling N P, coeff N b k.1 * x k * spinProd σ k.2

/-- The constrained pressure (3) of `d` replicas at inverse temperatures `β_l`, field `h`,
constraint set `C` and potential `Ψ`. -/
noncomputable def constrainedPressure (N : ℕ) (P : Finset ℕ) (b : ℕ → ℝ) (d : ℕ) (β : Fin d → ℝ)
    (h : ℝ) (C : Finset (Fin d → Fin N → Bool)) (Ψ : (Fin d → Fin N → Bool) → ℝ)
    (x : Coupling N P → ℝ) : ℝ :=
  (1 / (N : ℝ)) * Real.log (∑ σ ∈ C, Real.exp
    (∑ l, (β l * hamiltonian N P b x (σ l) + h * ∑ i, spin (σ l i)) + Ψ σ))

/-- The exponent `∑_l [β_l H(σ^l) + h ∑_i σ^l_i]` of `n` replicas with common disorder `x`. -/
noncomputable def replicaExponent (N : ℕ) (P : Finset ℕ) (b : ℕ → ℝ) (n : ℕ) (β : Fin n → ℝ)
    (h : ℝ) (x : Coupling N P → ℝ) (σ : Fin n → Fin N → Bool) : ℝ :=
  ∑ l, (β l * hamiltonian N P b x (σ l) + h * ∑ i, spin (σ l i))

/-- The average `⟨F⟩` of `F` under the product `⊗_{l ≤ n} G_{N,h,β_l}` of the Gibbs measures at
inverse temperatures `β_l`, common disorder `x` and field `h`. -/
noncomputable def replicaGibbsAvg (N : ℕ) (P : Finset ℕ) (b : ℕ → ℝ) (n : ℕ) (β : Fin n → ℝ)
    (h : ℝ) (F : (Fin n → Fin N → Bool) → ℝ) (x : Coupling N P → ℝ) : ℝ :=
  (∑ σ, Real.exp (replicaExponent N P b n β h x σ) * F σ) /
    ∑ σ, Real.exp (replicaExponent N P b n β h x σ)

/-- A coupling `(p, I)` of an `(N+1)`-site system is incident to the last site if `N+1 ∈ I`
(possibly more than once). -/
def IsIncident {N : ℕ} {P : Finset ℕ} (k : Coupling (N + 1) P) : Prop :=
  ∃ m, k.2 m = Fin.last N

instance {N : ℕ} {P : Finset ℕ} (k : Coupling (N + 1) P) : Decidable (IsIncident k) := by
  unfold IsIncident; infer_instance

/-- The coupling laws of `X^♯`: standard Gaussian on the couplings incident to the last site,
the laws `ν` elsewhere. -/
noncomputable def incidentGaussian {N : ℕ} {P : Finset ℕ} (ν : Coupling (N + 1) P → Measure ℝ) :
    Coupling (N + 1) P → Measure ℝ :=
  fun k => if IsIncident k then gaussianReal 0 1 else ν k

/-- The Lindeberg quantity `L_{N,p}(ε) = N^{-p} ∑_{I ∈ [N]^p} E[X_{(p,I)}^2 1{|a_{p,N} X_{(p,I)}| > ε}]`
for a fixed environment (coupling laws `ν`). -/
noncomputable def lindebergL (N : ℕ) (P : Finset ℕ) (b : ℕ → ℝ) (ν : Coupling N P → Measure ℝ)
    (p : P) (ε : ℝ) : ℝ :=
  ((N : ℝ) ^ (p : ℕ))⁻¹ * ∑ I : Fin (p : ℕ) → Fin N,
    ∫ y, Set.indicator {z : ℝ | ε < |coeff N b p * z|} (fun z => z ^ 2) y ∂(ν ⟨p, I⟩)

end SpinGlassUniv
