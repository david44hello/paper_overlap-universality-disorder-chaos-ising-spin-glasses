# What is proved, and what is outside the formalization

All statements are in `SpinGlassUniv/Paper/Statements.lean`, one theorem per claim, named by the paper's numbering. The definitions they use are in `SpinGlassUniv/Defs/`. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the paper's numbered results, with the Lean theorems that cover each one and its status. [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. One cited result is taken as given, as an explicit hypothesis of one theorem: the convergence of the Gaussian pressures (the Gaussian Parisi formula) in Corollary 2.8.

## How the paper's objects are written in Lean

- **Tilted averages on a finite set** (Lemma 2.4). A positive measure `μ` on a finite set is given by nonnegative weights with positive total; `B` bounds `|s|`, and `‖F‖` is the supremum norm of `F` (in Lean, any `M` with `|F| ≤ M`). `tiltMass μ s x = μ(e^{x s})`, `logTiltMass μ s = ψ`, and `tiltAvg μ s F = φ`, the average of `F` under `μ_x(dy) = e^{x s(y)} μ(dy) / μ(e^{x s})`. The derivatives are Lean's `deriv` and `iteratedDeriv`, and both functions are also proved three times continuously differentiable.
- **A real random variable** (Lemma 2.5) is a function `X` on a probability space with `E X^2 < ∞`, `E X = 0` and `E X^2 = 1`. Proposition 2.11 (i) uses only a common law with finite second moment. The standard normal law is Mathlib's `gaussianReal 0 1`.
- **Finite mixtures** (Equation (1), Lemma 2.6, Propositions 2.7 and 2.11). The orders form a finite set `P` of even integers `p ≥ 2`. A coupling is `k = (p, I)` with `p ∈ P` and `I ∈ [N]^p`, with coefficient `a_{p,N} = b_p N^{-(p-1)/2}`. Ising configurations are maps `Fin N → Bool`, with spin values `±1`. The Hamiltonian, the constrained pressure (3) and the product of Gibbs measures of `n` replicas with common disorder are written as in Section 2.
- **A fixed environment.** The couplings are independent, `X_k` with law `ν_k` of mean zero and variance one, so the disorder law is the product measure of the `ν_k`. The Gaussian disorder is the product of standard normal laws. In Proposition 2.11, `X^♯` has the laws `ν_k` off the couplings incident to the last site and standard normal laws on them.
- **Zero-field SK** (Section 7). The energy is `β N^{-1/2} ∑_{i<j} X_{ij} σ_i σ_j` with counting measure, and `L_N` is the logarithm of the partition function. `flipRow`, `zeroRow` and `setRow` reverse, zero, or replace the couplings incident to one site.

## What is proved

- **Lemma 2.4**, in full: `ψ' = μ_x(s)`, `0 ≤ ψ'' ≤ B^2`, `|ψ'''| ≤ 2B^3`, `|φ'| ≤ 2B‖F‖`, `|φ''| ≤ 8B^2‖F‖`, `|φ'''| ≤ 64B^3‖F‖`.
- **Lemma 2.5**, in full: the one-coordinate replacement bound for every `C^3` function with bounded second and third derivatives.
- **Lemma 2.6**, its main inequality, for finite mixtures and a fixed environment.
- **Equation (1)** for finite mixtures.
- **Proposition 2.7**, its step "Finite mixtures", for a fixed environment: the universality bound for constrained pressures, uniformly in the constraint, the potential, the field and the inverse temperatures; and its limit assertion `lim_{ε↓0} limsup_N ρ_N(ε, B) = 0` for an admissible sequence of coupling laws for a fixed finite mixture.
- **Corollary 2.8**, for finite mixtures and fixed environments, at every inverse temperature `β ≥ 0` and field `h`: if the Gaussian pressures converge to the Parisi value, so do the pressures for the general couplings. The convergence of the Gaussian pressures to the Parisi value is a hypothesis of the theorem: it is the Gaussian Parisi formula as used in Aronow and Lopatto, arXiv:2609.17442v1, p. 10, the sentence after (2.4). The Lean theorem transfers any given real limit of the Gaussian pressures; it does not define the Parisi functional.
- **Proposition 2.11**, its main display, for finite mixtures and a fixed environment; and its part (i) for one common law with finite second moment and a finite set of orders: the bound for every `N`, and `R_{N+1}(ε) → 0`.
- **Theorem 7.1, four steps of its proof**: reversing every coupling incident to a site leaves `L_N` unchanged; after averaging over the other standard normal incident couplings, a test of `L_N` is even in the remaining coordinate (an identity of the two integrals); restoring the incident couplings increases `L_N` pointwise; changing one coupling by `t` changes `L_N` by at most `|β t| / √N`.

## Where a Lean proof takes another route

- **Lemma 2.6.** The paper differentiates the expected pressure in each coefficient. The Lean proof increases the coefficients one coupling at a time and bounds each step by the supporting-slope (convexity) inequality for the log of the tilted mass, applied to that coordinate and to its quadratic complement; the linear term vanishes after integration because the coupling is centered. No derivative is taken under the expectation.
- **Proposition 2.11 (i).** The incident index tuples are counted through site symmetry and the distinct sites of a tuple, which gives the paper's bound `p (N+1)^{p-1}`.

## What is outside the formalization

- The limit theorems: Theorems 2.13, 3.1, 4.1, 5.1, 6.1 and 7.1, Corollary 6.2, Lemmas 2.15 and 5.2, Proposition 2.16 and the transferred inputs (I1)–(I8). Their proofs rest on the limit theory of mixed even spin glasses (the Parisi formula and the identification of the limiting overlap array) and of Ruelle probability cascades, and on the cited limiting law of the free energy; none of this is formalized here.
- Infinite mixtures and a random environment: the step "General mixtures" of Proposition 2.7, Corollary 2.8 beyond finite mixtures and fixed environments, the general case of Lemma 2.6 and of Proposition 2.11, and Proposition 2.11 (ii).
- The finite-size Lemmas 2.3, 2.9, 2.10 and 3.2, Remark 2.2, and the derivative bound for the plain pressure in Lemma 2.6.
- In Theorem 7.1, the consequences that the paper draws for its smooth tests (the vanishing of the cubic Taylor term and the bounds that follow) are outside the formalization.

## How this release was checked

These checks ran on the files of this release, built from an empty project with Lean 4.35.0 and the pinned versions of its dependencies:

- `bash scripts/check.sh` exits with the three lines shown in [README.md](README.md).
- For each of the 13 theorems, `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` (see also `PrintAxioms.lean`).
- Lean's kernel replay re-checked every declaration of the library.
- The exported declarations were checked again by seven independent runs: Lean's kernel in default and paranoid mode, Lean4Lean, con-leche, con-ron, and NanoDa (the bundled version and version 0.4.32).
- `lake comparator`, in standard mode, in `--paranoid` mode, and in standard mode with NanoDa 0.4.32, ended with `Your solution is okay!` each time.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
