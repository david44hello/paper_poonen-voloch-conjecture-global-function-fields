# Cryptographic Timestamp Proof — paper_poonen-voloch-conjecture-global-function-fields (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_poonen-voloch-conjecture-global-function-fields (v1)`
- **Proof Package Generated:** `2026-12-20 14:54:49 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e486633ac14a97797e9e67236a73f187ed50204ba8ae973f48662a0a0d3bbf90`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 14:54:40 UTC** (signed by DigiCert, serial `0x52A0F49322324D79BC1E218EF67CAE86`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 14:54 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `poonen_voloch_conjecture_global_function_fields_v1.pdf` | 496,634 | `5208da617ac61f39b0bea7eac8e312403f202c33ea6da2c4141f54f3b6041e07` |
| `poonen_voloch_conjecture_global_function_fields_v1_source.zip` | 18,944 | `799b45090f1499d0a391664bc1f6bbc8f9868bfd5caea68774643b8f8dcb1941` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e486633ac14a97797e9e67236a73f187ed50204ba8ae973f48662a0a0d3bbf90`) at **`2026-12-20 14:54:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `poonen_voloch_conjecture_global_function_fields_v1.pdf.tsr` certifies `poonen_voloch_conjecture_global_function_fields_v1.pdf` (SHA-256 `5208da617ac61f39b0bea7eac8e312403f202c33ea6da2c4141f54f3b6041e07`) at **`2026-12-20 14:54:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e486633ac14a97797e9e67236a73f187ed50204ba8ae973f48662a0a0d3bbf90`) — **Pending Bitcoin confirmation — submitted 2026-12-20 14:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `poonen_voloch_conjecture_global_function_fields_v1.pdf.ots` certifies `poonen_voloch_conjecture_global_function_fields_v1.pdf` (SHA-256 `5208da617ac61f39b0bea7eac8e312403f202c33ea6da2c4141f54f3b6041e07`) — **Pending Bitcoin confirmation — submitted 2026-12-20 14:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25454768
- **GitHub:** https://github.com/david44hello/paper_poonen-voloch-conjecture-global-function-fields/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25454768`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_poonen-voloch-conjecture-global-function-fields/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_poonen-voloch-conjecture-global-function-fields`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_poonen-voloch-conjecture-global-function-fields (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `poonen_voloch_conjecture_global_function_fields_v1.pdf` and `poonen_voloch_conjecture_global_function_fields_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
