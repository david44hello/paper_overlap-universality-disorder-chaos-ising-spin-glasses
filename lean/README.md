# Lean proofs: finite-size comparison estimates for Ising spin glasses with general disorder

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_overlap-universality-disorder-chaos-ising-spin-glasses).

This folder proves in Lean 4, with Lean's mathematical library, finite-size estimates of the paper's comparison argument: Lemma 2.4 (derivatives of Gibbs averages) and Lemma 2.5 (one-coordinate replacement) in full; for finite mixtures and a fixed environment, Equation (1), the main inequality of Lemma 2.6, the finite-size pressure bound of Proposition 2.7 and its limit assertion, and the main estimate of Proposition 2.11; Proposition 2.11 (i) for one common law and finitely many orders; Corollary 2.8 (the Parisi formula) for finite mixtures and fixed environments, given the Gaussian Parisi formula; and four steps of the proof of Theorem 7.1 (the whole-row gauge symmetry and the square test). Every theorem uses only Lean's three standard axioms; Corollary 2.8 takes the Gaussian Parisi formula as an explicit hypothesis. The paper's main limit theorems are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 13 distinct declarations across 13 mapped rows (19 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
