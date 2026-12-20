# Cryptographic Timestamp Proof — paper_reverse-square-functions-knapp-restriction (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_reverse-square-functions-knapp-restriction (v1)`
- **Proof Package Generated:** `2026-12-20 08:42:45 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e37c9c928035f865a86565b5db38dcd2b214923bb19b6ce60b85c9fd81219f80`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 08:42:39 UTC** (signed by DigiCert, serial `0x0187FC345ABE1E29E5CBAF46C110940D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 08:42 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `reverse_square_functions_knapp_restriction_v1.pdf` | 511,593 | `7491d3641afe2967d1564f87537984df030bcc3f9f1808f9846d5b66e4b73a13` |
| `reverse_square_functions_knapp_restriction_v1_source.zip` | 26,666 | `25eccaffd54ae5dc810bb3c360ad65927ac3b760895dfd53dec84d80e1b8bdbc` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e37c9c928035f865a86565b5db38dcd2b214923bb19b6ce60b85c9fd81219f80`) at **`2026-12-20 08:42:39 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `reverse_square_functions_knapp_restriction_v1.pdf.tsr` certifies `reverse_square_functions_knapp_restriction_v1.pdf` (SHA-256 `7491d3641afe2967d1564f87537984df030bcc3f9f1808f9846d5b66e4b73a13`) at **`2026-12-20 08:42:39 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e37c9c928035f865a86565b5db38dcd2b214923bb19b6ce60b85c9fd81219f80`) — **Pending Bitcoin confirmation — submitted 2026-12-20 08:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `reverse_square_functions_knapp_restriction_v1.pdf.ots` certifies `reverse_square_functions_knapp_restriction_v1.pdf` (SHA-256 `7491d3641afe2967d1564f87537984df030bcc3f9f1808f9846d5b66e4b73a13`) — **Pending Bitcoin confirmation — submitted 2026-12-20 08:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25444071
- **GitHub:** https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25444071`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_reverse-square-functions-knapp-restriction (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `reverse_square_functions_knapp_restriction_v1.pdf` and `reverse_square_functions_knapp_restriction_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
