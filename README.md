# Ising Spin-Glass Overlaps Are Universal, and Disorder Chaos Strikes at One Bond per Spin

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/BXOYS.ZPPXB  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25550286  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25322153  
**Preprint (Hexagon):** https://hexagonmath.org/2612.03680

This repository contains the manuscript (`v2`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Ising Spin-Glass Overlaps Are Universal, and Disorder Chaos Strikes at One Bond per Spin*.

## Summary

We prove that the entire equilibrium overlap array of every mixed even Ising spin glass with `∑_p 2^p b_p^2 < ∞` has the Gaussian Parisi limit for i.i.d. couplings of mean zero and variance one — including the pure Sherrington–Kirkpatrick model and its zero-field temperature chaos. At fixed inverse temperature `β > 1`, we determine the sharp `1/N` scale of disorder chaos under rate-one bond refreshment, identifying the Brownian reweighting crossover of a Ruelle probability cascade, the `u^(-1/4)` scaling law and exact quartic tail of cross-overlaps, shared-cluster moment spectra, transport and sampling lower bounds, and transfer of low-temperature `N^(1/6)` free-energy fluctuations under a finite `11/3` moment.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/overlap_universality_disorder_chaos_ising_spin_glasses_v2.pdf` | Manuscript PDF (`v2`, 26 pages) |
| `paper/overlap_universality_disorder_chaos_ising_spin_glasses_v2.tex` | LaTeX source (`v2`) |
| `lean/` | Lean 4 formalization, statement by statement in `lean/CLAIM_MAP.tsv` |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_overlap-universality-disorder-chaos-ising-spin-glasses/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 12 of 13 checked statements are proved unconditionally (Lemmas 2.4 and 2.5, four steps of the proof of Theorem 7.1, and, for finite mixtures and fixed environments, Equation 1, the main inequality of Lemma 2.6, Proposition 2.7, and the main estimate and part i of Proposition 2.11, the latter for one common law), and 1 (Corollary 2.8 for finite mixtures and fixed environments) is proved from the Gaussian Parisi formula, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems 2.13, 3.1, 4.1, 5.1, 6.1, and 7.1, Lemmas 2.3, 2.9, 2.10, 2.15, 3.2, and 5.2, Proposition 2.16, Corollary 6.2, and the results of Section 2 for general mixtures are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:09:47 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
