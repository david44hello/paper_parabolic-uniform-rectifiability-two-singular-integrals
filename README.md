# Two Singular Integrals Together Characterize Parabolic Uniform Rectifiability in Every Codimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/KSNDK.MJXGM  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25704407  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25646287

## Abstract

We characterize parabolic uniform rectifiability by two singular integrals. One is the spatial parabolic Riesz transform. The other has scalar kernel ∂_t[t(|x|⁴ + 16t²)^(−s/4)] and detects concentration in time. For a parabolically s-regular measure in d spatial dimensions, 0 < s < d + 2, simultaneous boundedness forces s = k + 2 with k a nonnegative integer and is equivalent to a square estimate for distances to vertical k-planes. Uniformly large time projections of balls can replace the scalar test. Under either joint criterion the time marginals of ball restrictions obey a uniform power estimate. The time-even part of the spatial transform suffices in both criteria. For s = k + 2 with k a nonnegative integer, the higher spatial dimension condition of Hoffman and Jaye together with L² boundedness of the spatial transform guarantees the square estimate exactly in codimensions one and two. The square estimate implies L² bounds for all smooth spatially odd Calderón–Zygmund kernels of dimension s, including when k = 0.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_parabolic-uniform-rectifiability-two-singular-integrals/tree/main/lean

Lean 4 (`v4.37.1`) proofs of Theorems 1.1 and 1.2 and Corollary 7.1 of version 1, checked via `lake comparator` against `lean/RegistryChallenge.lean` and independently verified with `nanoda` (`25` compared statements: `1` unconditional statement, `high_codimension`, giving the compact counterexamples in Theorem 1.2, and `24` conditional statements taking explicit cited theorems from the literature as typed hypotheses). The cited external theorems are not proved here; they are passed as explicit parameters, with no custom Lean axioms and no steps of this paper assumed.

The [Lean README](lean/README.md) details every declaration, cited hypothesis, and verification command. The [claim map](lean/CLAIM_MAP.tsv) and [proof guide](lean/WHAT_TO_READ.md) index the individual declarations.

Theorem numbers as in version 1 of the paper.

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_parabolic-uniform-rectifiability-two-singular-integrals/

## Contents

- `paper/parabolic_uniform_rectifiability_two_singular_integrals_v2.pdf`: the paper (v2, 20 pages).
- `paper/parabolic_uniform_rectifiability_two_singular_integrals_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `LICENSE`: rights notice for the Lean files and documentation.
- `NOTICE`, `licenses/Apache-2.0.txt`: third-party attribution and license text for two adapted files.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 files and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. All rights reserved (see [LICENSE](LICENSE)). Two adapted third-party files retain their Apache-2.0 license as recorded in [NOTICE](NOTICE) and [licenses/Apache-2.0.txt](licenses/Apache-2.0.txt). Mathlib and Lean are separate dependencies under their own licenses.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_parabolic-uniform-rectifiability-two-singular-integrals/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_parabolic-uniform-rectifiability-two-singular-integrals/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (548 files: `lean/`, `LICENSE`, `NOTICE`, `licenses/Apache-2.0.txt`) | RFC 3161 (DigiCert): `2026-12-28 01:50:16 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-28 01:50 UTC`
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_parabolic-uniform-rectifiability-two-singular-integrals/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_parabolic-uniform-rectifiability-two-singular-integrals/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 05:05:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981647** (`2026-12-26 05:12:05 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_parabolic-uniform-rectifiability-two-singular-integrals/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_parabolic-uniform-rectifiability-two-singular-integrals/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 04:06:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981938** (`2026-12-28 04:27:09 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
