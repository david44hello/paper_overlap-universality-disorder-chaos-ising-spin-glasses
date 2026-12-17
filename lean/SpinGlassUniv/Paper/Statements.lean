-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassUniv.Defs.Gibbs
public import SpinGlassUniv.Defs.SK
public import SpinGlassUniv.Defs.Couplings
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import SpinGlassUniv.Proofs.Counting
public import SpinGlassUniv.Proofs.SKGauge
public import SpinGlassUniv.Proofs.OneCoordinate
public import SpinGlassUniv.Proofs.SKEven
public import SpinGlassUniv.Proofs.TiltDerivs
public import SpinGlassUniv.Proofs.Incident
public import SpinGlassUniv.Proofs.IncidentTail
public import SpinGlassUniv.Proofs.Pressure
public import SpinGlassUniv.Proofs.Monotonicity
public import SpinGlassUniv.Proofs.ParisiTransfer

/-!
# The paper's claims

One theorem per formalized claim of the paper, named by the paper's numbering. The paper's limit
theorems (Theorems 2.13, 3.1, 4.1, 5.1, 6.1, 7.1 and their corollaries) rest on the cited limit
theory of mixed even spin glasses and of Ruelle probability cascades and are not formalized here;
the rows below are the paper's finite-size estimates and named proof steps.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlassUniv

/-! ## Section 2: three elementary estimates and constrained pressures -/

/-- Lemma 2.4 (Derivatives of Gibbs averages). Let `Ω` be finite, `μ` a positive measure on `Ω`,
`s : Ω → [-B, B]` and `μ_x(dy) = e^{x s(y)} μ(dy) / μ(e^{x s})`. For `F : Ω → ℝ` with `|F| ≤ M` put
`φ(x) = μ_x(F)` and `ψ(x) = log μ(e^{x s})`. Then `ψ' = μ_x(s)`, `0 ≤ ψ'' ≤ B^2`, `|ψ'''| ≤ 2B^3`,
`|φ'| ≤ 2BM`, `|φ''| ≤ 8B^2 M`, `|φ'''| ≤ 64 B^3 M` (both functions are three times continuously
differentiable). -/
theorem lemma_2_4 {Ω : Type*} [Fintype Ω] (μ s F : Ω → ℝ) (B M : ℝ)
    (hμ : ∀ y, 0 ≤ μ y) (hμpos : 0 < ∑ y, μ y)
    (hs : ∀ y, |s y| ≤ B) (hF : ∀ y, |F y| ≤ M) (x : ℝ) :
    ContDiff ℝ 3 (logTiltMass μ s) ∧ ContDiff ℝ 3 (tiltAvg μ s F) ∧
    deriv (logTiltMass μ s) x = tiltAvg μ s s x ∧
    0 ≤ iteratedDeriv 2 (logTiltMass μ s) x ∧ iteratedDeriv 2 (logTiltMass μ s) x ≤ B ^ 2 ∧
    |iteratedDeriv 3 (logTiltMass μ s) x| ≤ 2 * B ^ 3 ∧
    |deriv (tiltAvg μ s F) x| ≤ 2 * B * M ∧
    |iteratedDeriv 2 (tiltAvg μ s F) x| ≤ 8 * B ^ 2 * M ∧
    |iteratedDeriv 3 (tiltAvg μ s F) x| ≤ 64 * B ^ 3 * M :=
  lemma_2_4_proof μ s F B M hμ hμpos hs hF x

/-- Lemma 2.5 (One-coordinate replacement). Let `f ∈ C^3(ℝ)` with `|f''| ≤ M₂` and `|f'''| ≤ M₃`.
Let `X` be a real random variable with `E X = 0` and `E X^2 = 1`, let `Z ∼ N(0,1)`, and let
`a > 0`, `ε > 0`. Then
`|E f(aX) - E f(aZ)| ≤ M₂ a^2 E[X^2 1{|aX| > ε}] + (M₃/6) ε a^2 + (M₃/3) a^3`. -/
theorem lemma_2_5 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℝ → ℝ) (M₂ M₃ : ℝ) (hf : ContDiff ℝ 3 f)
    (hf2 : ∀ y, |iteratedDeriv 2 f y| ≤ M₂) (hf3 : ∀ y, |iteratedDeriv 3 f y| ≤ M₃)
    (X : Ω → ℝ) (hX : MemLp X 2 P) (hmean : ∫ ω, X ω ∂P = 0) (hvar : ∫ ω, X ω ^ 2 ∂P = 1)
    (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    |∫ ω, f (a * X ω) ∂P - ∫ z, f (a * z) ∂(gaussianReal 0 1)| ≤
      M₂ * a ^ 2 * ∫ ω, Set.indicator {ω | ε < |a * X ω|} (fun ω => X ω ^ 2) ω ∂P
        + M₃ / 6 * ε * a ^ 2 + M₃ / 3 * a ^ 3 :=
  lemma_2_5_proof P f M₂ M₃ hf hf2 hf3 X hX hmean hvar a ε ha hε

/-- Lemma 2.6 (Monotonicity in the coefficients), its main inequality, for a finite mixture and a
fixed environment (couplings independent with laws `ν_k` of mean zero and variance one; the Gaussian
disorder is the case `ν_k = N(0,1)`). With `B = d β̄`, if `0 ≤ b ≤ b'` coordinatewise on the orders
`P`, then `0 ≤ E F_N(b') - E F_N(b) ≤ (B^2/2) ∑_p (b'_p^2 - b_p^2)`, uniformly in `C`, `Ψ`, `h` and
`β ∈ [0, β̄]^d`. -/
theorem lemma_2_6_finite_mixtures (N : ℕ) (hN : 0 < N) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Even p ∧ 2 ≤ p) (b b' : ℕ → ℝ) (hb : ∀ p, 0 ≤ b p)
    (hbb' : ∀ p ∈ P, b p ≤ b' p)
    (ν : Coupling N P → Measure ℝ) [∀ k, IsProbabilityMeasure (ν k)]
    (hν2 : ∀ k, Integrable (fun y => y ^ 2) (ν k))
    (hνmean : ∀ k, ∫ y, y ∂(ν k) = 0) (hνvar : ∀ k, ∫ y, y ^ 2 ∂(ν k) = 1)
    (d : ℕ) (hd : 1 ≤ d) (βbar : ℝ) (β : Fin d → ℝ) (hβ : ∀ l, 0 ≤ β l ∧ β l ≤ βbar) (h : ℝ)
    (C : Finset (Fin d → Fin N → Bool)) (hC : C.Nonempty) (Ψ : (Fin d → Fin N → Bool) → ℝ) :
    0 ≤ ∫ x, constrainedPressure N P b' d β h C Ψ x ∂(Measure.pi ν)
        - ∫ x, constrainedPressure N P b d β h C Ψ x ∂(Measure.pi ν) ∧
    ∫ x, constrainedPressure N P b' d β h C Ψ x ∂(Measure.pi ν)
        - ∫ x, constrainedPressure N P b d β h C Ψ x ∂(Measure.pi ν)
      ≤ ((d : ℝ) * βbar) ^ 2 / 2 * ∑ p ∈ P, (b' p ^ 2 - b p ^ 2) :=
  lemma_2_6_finite_mixtures_proof N hN P hP b b' hb hbb' ν hν2 hνmean hνvar d hd βbar β hβ h C hC Ψ

/-- Equation (1) for a finite mixture (orders `p ∈ P`, all `p ≥ 2`, `b_p ≥ 0`):
`N^{-1} ∑_k a_k^2 = ∑_p b_p^2 = ξ(1)` and
`N^{-1} ∑_k a_k^3 = ∑_p b_p^3 N^{-(p-1)/2} ≤ N^{-1/2} ∑_p b_p^3`. -/
theorem eq_1 (N : ℕ) (hN : 0 < N) (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p)
    (b : ℕ → ℝ) (hb : ∀ p, 0 ≤ b p) :
    (1 / (N : ℝ)) * ∑ k : Coupling N P, coeff N b k.1 ^ 2 = ∑ p ∈ P, b p ^ 2 ∧
    (1 / (N : ℝ)) * ∑ k : Coupling N P, coeff N b k.1 ^ 3
      = ∑ p ∈ P, b p ^ 3 * (N : ℝ) ^ (-(((p : ℝ) - 1) / 2)) ∧
    ∑ p ∈ P, b p ^ 3 * (N : ℝ) ^ (-(((p : ℝ) - 1) / 2))
      ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ p ∈ P, b p ^ 3 :=
  eq_1_proof N hN P hP b hb

/-- Proposition 2.7 (Universality of constrained pressures), its "Finite mixtures" step, for a
fixed environment. The orders form a finite set `P` of even integers `p ≥ 2`; the couplings are
independent with laws `ν_k` of mean zero and variance one (product measure `Measure.pi ν`), and `Z`
has independent standard Gaussian couplings. With `B = d β̄`, for every `ε ∈ (0, 1]`,
`|E F^X_N(b) - E F^Z_N(b)| ≤ B^2 Λ_N(ε) + (B^3/3) ξ(1) ε + (2B^3/3) N^{-1/2} ∑_p b_p^3`,
where `Λ_N(ε) = ∑_p b_p^2 L_{N,p}(ε)` and `ξ(1) = ∑_p b_p^2`, uniformly in `C`, `Ψ`, `h` and
`β ∈ [0, β̄]^d`. -/
theorem prop_2_7_finite_mixtures (N : ℕ) (hN : 0 < N) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Even p ∧ 2 ≤ p) (b : ℕ → ℝ) (hb : ∀ p, 0 ≤ b p)
    (ν : Coupling N P → Measure ℝ) [∀ k, IsProbabilityMeasure (ν k)]
    (hν2 : ∀ k, Integrable (fun y => y ^ 2) (ν k))
    (hνmean : ∀ k, ∫ y, y ∂(ν k) = 0) (hνvar : ∀ k, ∫ y, y ^ 2 ∂(ν k) = 1)
    (d : ℕ) (hd : 1 ≤ d) (βbar : ℝ) (β : Fin d → ℝ) (hβ : ∀ l, 0 ≤ β l ∧ β l ≤ βbar) (h : ℝ)
    (C : Finset (Fin d → Fin N → Bool)) (hC : C.Nonempty) (Ψ : (Fin d → Fin N → Bool) → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |∫ x, constrainedPressure N P b d β h C Ψ x ∂(Measure.pi ν)
        - ∫ x, constrainedPressure N P b d β h C Ψ x ∂(Measure.pi fun _ => gaussianReal 0 1)|
      ≤ ((d : ℝ) * βbar) ^ 2 * ∑ p : P, b p ^ 2 * lindebergL N P b ν p ε
        + ((d : ℝ) * βbar) ^ 3 / 3 * (∑ p ∈ P, b p ^ 2) * ε
        + 2 * ((d : ℝ) * βbar) ^ 3 / 3 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ p ∈ P, b p ^ 3 :=
  prop_2_7_finite_mixtures_proof N hN P hP b hb ν hν2 hνmean hνvar d hd βbar β hβ h C hC Ψ ε hε hε1

/-- Proposition 2.7, its limit assertion, for finite mixtures: for an admissible sequence of fixed
environments (`L_{N,p}(ε) → 0` as `N → ∞` for every order `p ∈ P` and every `ε > 0`) and every
`B ≥ 0`, `lim_{ε↓0} limsup_N ρ_N(ε, B) = 0`, where
`ρ_N(ε, B) = B^2 Λ_N(ε) + (B^3/3) ξ(1) ε + (2B^3/3) N^{-1/2} ∑_p b_p^3`: for every `η > 0` there is
`ε₀ > 0` such that for every `ε ∈ (0, ε₀]`, eventually in `N`, `ρ_N(ε, B) ≤ η`. -/
theorem prop_2_7_limit_finite_mixtures (P : Finset ℕ) (hP : ∀ p ∈ P, Even p ∧ 2 ≤ p)
    (b : ℕ → ℝ) (hb : ∀ p, 0 ≤ b p) (ν : (N : ℕ) → Coupling N P → Measure ℝ)
    (hadm : ∀ ε > 0, ∀ p : P,
      Filter.Tendsto (fun N => lindebergL N P b (ν N) p ε) Filter.atTop (nhds 0))
    (B : ℝ) (hB : 0 ≤ B) :
    ∀ η > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ᶠ N in Filter.atTop,
      B ^ 2 * ∑ p : P, b p ^ 2 * lindebergL N P b (ν N) p ε
        + B ^ 3 / 3 * (∑ p ∈ P, b p ^ 2) * ε
        + 2 * B ^ 3 / 3 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ p ∈ P, b p ^ 3 ≤ η :=
  prop_2_7_limit_finite_mixtures_proof P hP b hb ν hadm B hB

/-- Corollary 2.8 (Parisi formula), for finite mixtures and fixed environments, given the Gaussian
Parisi formula. For an admissible sequence of coupling laws (mean zero, variance one,
`L_{N,p}(ε) → 0`), every inverse temperature `β ≥ 0` (the mixture `β^2 ξ`) and every field `h`: if
the Gaussian pressures `E F^Z_{N,h}` converge to the Parisi value `parisiValue` (the cited Gaussian Parisi
formula, taken here as the hypothesis `hParisi`), then `E F^X_{N,h} → parisiValue`. -/
theorem cor_2_8_finite_mixtures (P : Finset ℕ) (hP : ∀ p ∈ P, Even p ∧ 2 ≤ p)
    (b : ℕ → ℝ) (hb : ∀ p, 0 ≤ b p) (ν : (N : ℕ) → Coupling N P → Measure ℝ)
    [∀ N k, IsProbabilityMeasure (ν N k)]
    (hν2 : ∀ N k, Integrable (fun y => y ^ 2) (ν N k))
    (hνmean : ∀ N k, ∫ y, y ∂(ν N k) = 0) (hνvar : ∀ N k, ∫ y, y ^ 2 ∂(ν N k) = 1)
    (hadm : ∀ ε > 0, ∀ p : P,
      Filter.Tendsto (fun N => lindebergL N P b (ν N) p ε) Filter.atTop (nhds 0))
    (β h parisiValue : ℝ) (hβ : 0 ≤ β)
    (hParisi : Filter.Tendsto (fun N => ∫ x, constrainedPressure N P b 1 (fun _ => β) h Finset.univ
        (fun _ => 0) x ∂(Measure.pi fun _ : Coupling N P => gaussianReal 0 1))
      Filter.atTop (nhds parisiValue)) :
    Filter.Tendsto (fun N => ∫ x, constrainedPressure N P b 1 (fun _ => β) h Finset.univ
        (fun _ => 0) x ∂(Measure.pi (ν N)))
      Filter.atTop (nhds parisiValue) :=
  cor_2_8_finite_mixtures_proof P hP b hb ν hν2 hνmean hνvar hadm β h parisiValue hβ hParisi

/-- Proposition 2.11 (Incident replacement on bounded tests), its main display, for a finite mixture
and a fixed environment. In an `(N+1)`-site system let `X^♯` agree with `X` off the couplings incident
to the last site and be standard Gaussian on them (product measure `Measure.pi (incidentGaussian ν)`).
For `n ≥ 1` replicas at inverse temperatures `β_l ∈ [0, β̄]`, field `h`, every bounded
`F : ({-1,1}^{N+1})^n → ℝ` (`|F| ≤ M`) and every `ε ∈ (0, 1]`, with `B = n β̄`,
`|E⟨F⟩^X - E⟨F⟩^{X^♯}| ≤ M (8 B^2 R_{N+1}(ε) + (32/3) B^3 κ(1) ε + (64/3) B^3 (N+1)^{-1/2} ∑_p p b_p^3)`,
where `R_{N+1}(ε) = ∑_{k incident} a_k^2 E[X_k^2 1{|a_k X_k| > ε}]` and `κ(1) = ∑_p p b_p^2`. -/
theorem prop_2_11_finite_mixtures (N : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Even p ∧ 2 ≤ p) (b : ℕ → ℝ) (hb : ∀ p, 0 ≤ b p)
    (ν : Coupling (N + 1) P → Measure ℝ) [∀ k, IsProbabilityMeasure (ν k)]
    (hν2 : ∀ k, Integrable (fun y => y ^ 2) (ν k))
    (hνmean : ∀ k, ∫ y, y ∂(ν k) = 0) (hνvar : ∀ k, ∫ y, y ^ 2 ∂(ν k) = 1)
    (n : ℕ) (hn : 1 ≤ n) (βbar : ℝ) (β : Fin n → ℝ) (hβ : ∀ l, 0 ≤ β l ∧ β l ≤ βbar) (h : ℝ)
    (F : (Fin n → Fin (N + 1) → Bool) → ℝ) (M : ℝ) (hF : ∀ σ, |F σ| ≤ M)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |∫ x, replicaGibbsAvg (N + 1) P b n β h F x ∂(Measure.pi ν)
        - ∫ x, replicaGibbsAvg (N + 1) P b n β h F x ∂(Measure.pi (incidentGaussian ν))|
      ≤ M * (8 * ((n : ℝ) * βbar) ^ 2 *
            (∑ k : Coupling (N + 1) P, if IsIncident k then coeff (N + 1) b k.1 ^ 2 *
              ∫ y, Set.indicator {z : ℝ | ε < |coeff (N + 1) b k.1 * z|} (fun z => z ^ 2) y ∂(ν k)
              else 0)
          + 32 / 3 * ((n : ℝ) * βbar) ^ 3 * (∑ p ∈ P, (p : ℝ) * b p ^ 2) * ε
          + 64 / 3 * ((n : ℝ) * βbar) ^ 3 * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))
              * ∑ p ∈ P, (p : ℝ) * b p ^ 3) :=
  prop_2_11_finite_mixtures_proof N P hP b hb ν hν2 hνmean hνvar n hn βbar β hβ h F M hF ε hε hε1

/-- Proposition 2.11 (i), for a finite set of orders: for couplings with one common law `ν₀` (trivial
environment, as in Remark 2.2 (1)),
`R_{N+1}(ε) ≤ ∑_{p : b_p > 0} p b_p^2 E[X^2 1{|X| > ε (N+1)^{(p-1)/2} / b_p}]` for every `N`
(inactive orders contribute nothing), and `R_{N+1}(ε) → 0` as `N → ∞` (the limit is stated for
`R_{N+1}(ε)`). -/
theorem prop_2_11_i (P : Finset ℕ) (hP : ∀ p ∈ P, Even p ∧ 2 ≤ p) (b : ℕ → ℝ)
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
      Filter.atTop (nhds 0) :=
  prop_2_11_i_proof P hP b hb ν₀ hν2 ε hε

/-! ## Section 7: the whole-row gauge and the square test -/

/-- Theorem 7.1, proof step "Cancellation and counting": reversing every coupling incident to a
site `k` leaves the zero-field SK log partition function unchanged (substitute `σ_k ↦ -σ_k`). -/
theorem thm_7_1_row_reversal {N : ℕ} (β : ℝ) (X : Fin N → Fin N → ℝ) (k : Fin N) :
    skLogZ β (flipRow k X) = skLogZ β X :=
  thm_7_1_row_reversal_proof β X k

/-- Theorem 7.1, proof step "Cancellation and counting": in a single term, the test averaged over the
other (standard Gaussian) incident couplings is even in the one remaining coordinate, for every
test `ψ` and every value of the couplings not incident to `k` (an identity of the two integrals). -/
theorem thm_7_1_single_term_even {N : ℕ} (β : ℝ) (X : Fin N → Fin N → ℝ) (k j₀ : Fin N)
    (ψ : ℝ → ℝ) (x : ℝ) :
    ∫ y, ψ (skLogZ β (setRow k (Function.update y j₀ (-x)) X))
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)
      = ∫ y, ψ (skLogZ β (setRow k (Function.update y j₀ x) X))
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
  thm_7_1_single_term_even_proof β X k j₀ ψ x

/-- Theorem 7.1, proof step "The square test": with every coupling incident to site `k` set to
zero, restoring the incident entries increases the log partition function pointwise (summing over
the spin at `k` inserts a hyperbolic cosine). -/
theorem thm_7_1_restore_increases {N : ℕ} (β : ℝ) (X : Fin N → Fin N → ℝ) (k : Fin N) :
    skLogZ β (zeroRow k X) ≤ skLogZ β X :=
  thm_7_1_restore_increases_proof β X k

/-- Theorem 7.1, proof step "The square test": changing one coupling coordinate by `x` in the
exponent (that is, `X_{ij}` by `t` with `x = β t / √N`) changes `L_N` by at most `|x|`. -/
theorem thm_7_1_one_coordinate_change {N : ℕ} (β : ℝ) (X : Fin N → Fin N → ℝ) (i j : Fin N)
    (t : ℝ) :
    |skLogZ β (bumpEntry i j t X) - skLogZ β X| ≤ |β * t / Real.sqrt N| :=
  thm_7_1_one_coordinate_change_proof β X i j t

end SpinGlassUniv
