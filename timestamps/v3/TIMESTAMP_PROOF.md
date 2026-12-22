# Cryptographic Timestamp Proof — paper_poonen-voloch-conjecture-global-function-fields (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_poonen-voloch-conjecture-global-function-fields (v3)`
- **Proof Package Generated:** `2026-12-22 15:29:21 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `368f1a89274c9cad4dc754dff71f4d08d398d1b8265dea5ccdb9a4bbe9c9399a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 15:29:15 UTC** (signed by DigiCert, serial `0x92D484C22294DF620E3704ACE545C074`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 15:29 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `poonen_voloch_conjecture_global_function_fields_v3.pdf` | 498,272 | `55348d0084f29fe781dc87e604e327298f8b205e083a7292e806164229cfdd82` |
| `poonen_voloch_conjecture_global_function_fields_v3.tex` | 52,362 | `d68822c29703c54670913a5c97bbb5b2ded0890c300b3d6681c783bd0e891aae` |
| `poonen_voloch_conjecture_global_function_fields_v3_source.zip` | 19,465 | `1dbf7be6f20b9fd79300249b167d38db6676e30eccca62f6718be022196b933e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `368f1a89274c9cad4dc754dff71f4d08d398d1b8265dea5ccdb9a4bbe9c9399a`) at **`2026-12-22 15:29:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `poonen_voloch_conjecture_global_function_fields_v3.pdf.tsr` certifies `poonen_voloch_conjecture_global_function_fields_v3.pdf` (SHA-256 `55348d0084f29fe781dc87e604e327298f8b205e083a7292e806164229cfdd82`) at **`2026-12-22 15:29:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `368f1a89274c9cad4dc754dff71f4d08d398d1b8265dea5ccdb9a4bbe9c9399a`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:29 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `poonen_voloch_conjecture_global_function_fields_v3.pdf.ots` certifies `poonen_voloch_conjecture_global_function_fields_v3.pdf` (SHA-256 `55348d0084f29fe781dc87e604e327298f8b205e083a7292e806164229cfdd82`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:29 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25529795
- **GitHub:** https://github.com/david44hello/paper_poonen-voloch-conjecture-global-function-fields/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25529795`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_poonen-voloch-conjecture-global-function-fields/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_poonen-voloch-conjecture-global-function-fields`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_poonen-voloch-conjecture-global-function-fields (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `poonen_voloch_conjecture_global_function_fields_v3.pdf` and `poonen_voloch_conjecture_global_function_fields_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
