# Cryptographic Timestamp Proof — paper_reverse-square-functions-knapp-restriction (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_reverse-square-functions-knapp-restriction (v4)`
- **Proof Package Generated:** `2026-12-24 02:28:23 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `20e1ac5cd29db43642a017669e87510bf1cfdb5f21e27e162003dd4774cb0014`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 02:28:17 UTC** (signed by DigiCert, serial `0xD4F60E161DB2071BA69465B7D60D4DF6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 02:28 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `reverse_square_functions_knapp_restriction_v4.pdf` | 682,910 | `abde59776fcff3cf695803c34230390b70588b365e3c817550b7c53235ba6d25` |
| `reverse_square_functions_knapp_restriction_v4.tex` | 126,096 | `8c8dd0485b2965a0f3f482785d30d13a221e965cb7cbc481e05e11697861adc2` |
| `reverse_square_functions_knapp_restriction_v4_source.zip` | 44,112 | `04eb25e7ed2999f5cc67531af74191d345a5ec45e20c6692fed40fcfd9ef5691` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `20e1ac5cd29db43642a017669e87510bf1cfdb5f21e27e162003dd4774cb0014`) at **`2026-12-24 02:28:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `reverse_square_functions_knapp_restriction_v4.pdf.tsr` certifies `reverse_square_functions_knapp_restriction_v4.pdf` (SHA-256 `abde59776fcff3cf695803c34230390b70588b365e3c817550b7c53235ba6d25`) at **`2026-12-24 02:28:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `20e1ac5cd29db43642a017669e87510bf1cfdb5f21e27e162003dd4774cb0014`) — **Pending Bitcoin confirmation — submitted 2026-12-24 02:28 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `reverse_square_functions_knapp_restriction_v4.pdf.ots` certifies `reverse_square_functions_knapp_restriction_v4.pdf` (SHA-256 `abde59776fcff3cf695803c34230390b70588b365e3c817550b7c53235ba6d25`) — **Pending Bitcoin confirmation — submitted 2026-12-24 02:28 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25586143
- **GitHub:** https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25586143`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_reverse-square-functions-knapp-restriction (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `reverse_square_functions_knapp_restriction_v4.pdf` and `reverse_square_functions_knapp_restriction_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
