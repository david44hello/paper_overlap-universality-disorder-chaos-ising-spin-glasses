# Ising Spin-Glass Overlaps Are Universal, and Disorder Chaos Strikes at One Bond per Spin

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Ising Spin-Glass Overlaps Are Universal, and Disorder Chaos Strikes at One Bond per Spin*.

## Summary

We prove that the entire equilibrium overlap array of every mixed even Ising spin glass with `∑_p 2^p b_p^2 < ∞` has the Gaussian Parisi limit for i.i.d. couplings of mean zero and variance one — including the pure Sherrington–Kirkpatrick model and its zero-field temperature chaos. At fixed inverse temperature `β > 1`, we determine the sharp `1/N` scale of disorder chaos under rate-one bond refreshment, identifying the Brownian reweighting crossover of a Ruelle probability cascade, the `u^(-1/4)` scaling law and exact quartic tail of cross-overlaps, shared-cluster moment spectra, transport and sampling lower bounds, and transfer of low-temperature `N^(1/6)` free-energy fluctuations under a finite `11/3` moment.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/overlap_universality_disorder_chaos_ising_spin_glasses_v1.pdf` | Frozen `v1` manuscript PDF (26 pages) |
| `paper/overlap_universality_disorder_chaos_ising_spin_glasses.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`SpinGlassUniv`, `12` unconditional `PROVED` + `1` conditional `PROVED GIVEN` = `13` mapped declarations across `23` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`12` unconditional `PROVED` + `1` conditional `PROVED GIVEN` = `13` mapped declarations, `0` custom axioms; main limit theorems and Ruelle-cascade theory kept in paper):** Finite-size steps of the comparison argument are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, including Lemmas 2.4 and 2.5; for finite mixtures and fixed environments, Equation (1), Lemma 2.6, Proposition 2.7 with its limit assertion, Proposition 2.11, and Corollary 2.8 (given the Gaussian Parisi formula); and four finite-size steps of Theorem 7.1. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
