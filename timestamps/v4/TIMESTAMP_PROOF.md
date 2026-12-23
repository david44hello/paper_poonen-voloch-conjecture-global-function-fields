# Cryptographic Timestamp Proof — paper_poonen-voloch-conjecture-global-function-fields (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_poonen-voloch-conjecture-global-function-fields (v4)`
- **Proof Package Generated:** `2026-12-23 02:04:11 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `3495912cd2d12bff859366e177784b53240d3e21d88a4ad596e7593f2ffb3851`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:04:05 UTC** (signed by DigiCert, serial `0x65EAA1C24F139473A95B53DFC7BE0BCC`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:04 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `poonen_voloch_conjecture_global_function_fields_v4.pdf` | 705,244 | `961d58c36899d1945a8c073b6fc5d2c07d4b7e1f3277c2afcc5d59c8a41d14c0` |
| `poonen_voloch_conjecture_global_function_fields_v4.tex` | 78,131 | `646bc6b73a35200b9b7b7526f6af66cf5766d3c8276e4017f319224caef75481` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `3495912cd2d12bff859366e177784b53240d3e21d88a4ad596e7593f2ffb3851`) at **`2026-12-23 02:04:05 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `poonen_voloch_conjecture_global_function_fields_v4.pdf.tsr` certifies `poonen_voloch_conjecture_global_function_fields_v4.pdf` (SHA-256 `961d58c36899d1945a8c073b6fc5d2c07d4b7e1f3277c2afcc5d59c8a41d14c0`) at **`2026-12-23 02:04:05 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `3495912cd2d12bff859366e177784b53240d3e21d88a4ad596e7593f2ffb3851`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:04 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `poonen_voloch_conjecture_global_function_fields_v4.pdf.ots` certifies `poonen_voloch_conjecture_global_function_fields_v4.pdf` (SHA-256 `961d58c36899d1945a8c073b6fc5d2c07d4b7e1f3277c2afcc5d59c8a41d14c0`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:04 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549020
- **GitHub:** https://github.com/david44hello/paper_poonen-voloch-conjecture-global-function-fields/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549020`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_poonen-voloch-conjecture-global-function-fields/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_poonen-voloch-conjecture-global-function-fields`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_poonen-voloch-conjecture-global-function-fields (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `poonen_voloch_conjecture_global_function_fields_v4.pdf` and `poonen_voloch_conjecture_global_function_fields_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
