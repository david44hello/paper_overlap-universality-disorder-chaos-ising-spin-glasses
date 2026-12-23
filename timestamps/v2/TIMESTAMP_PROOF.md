# Cryptographic Timestamp Proof — paper_overlap-universality-disorder-chaos-ising-spin-glasses (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_overlap-universality-disorder-chaos-ising-spin-glasses (v2)`
- **Proof Package Generated:** `2026-12-23 03:09:53 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `d715268341f5f9835522c8c8cf5069bc734eec0275a5e297ea1bb256104d17fc`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:09:47 UTC** (signed by DigiCert, serial `0x51EF1E659AF792CAA2E3470C067039A1`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:09 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `overlap_universality_disorder_chaos_ising_spin_glasses_v2_frozen.pdf` | 575,263 | `5653de41a181c84cebc2b50fc8bf93ba76cb8c554f398f269c9b1faedd1f6975` |
| `overlap_universality_disorder_chaos_ising_spin_glasses_v2.tex` | 113,812 | `e4ba13a41755c9f4f28026deec2792d21473ca59134ea76e7f4ad8188dc66b65` |
| `overlap_universality_disorder_chaos_ising_spin_glasses_v2_source.zip` | 40,495 | `392812b90266f7332aae559c78965fdc6a7eefa23700412a2e9af5dc8be5e854` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `d715268341f5f9835522c8c8cf5069bc734eec0275a5e297ea1bb256104d17fc`) at **`2026-12-23 03:09:47 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `overlap_universality_disorder_chaos_ising_spin_glasses_v2_frozen.pdf.tsr` certifies `overlap_universality_disorder_chaos_ising_spin_glasses_v2_frozen.pdf` (SHA-256 `5653de41a181c84cebc2b50fc8bf93ba76cb8c554f398f269c9b1faedd1f6975`) at **`2026-12-23 03:09:47 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `d715268341f5f9835522c8c8cf5069bc734eec0275a5e297ea1bb256104d17fc`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:09 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `overlap_universality_disorder_chaos_ising_spin_glasses_v2_frozen.pdf.ots` certifies `overlap_universality_disorder_chaos_ising_spin_glasses_v2_frozen.pdf` (SHA-256 `5653de41a181c84cebc2b50fc8bf93ba76cb8c554f398f269c9b1faedd1f6975`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:09 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550286
- **GitHub:** https://github.com/david44hello/paper_overlap-universality-disorder-chaos-ising-spin-glasses/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550286`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_overlap-universality-disorder-chaos-ising-spin-glasses/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_overlap-universality-disorder-chaos-ising-spin-glasses`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `overlap_universality_disorder_chaos_ising_spin_glasses_v2_frozen.pdf` and `overlap_universality_disorder_chaos_ising_spin_glasses_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
