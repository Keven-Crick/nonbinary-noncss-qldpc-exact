# Prime-Qudit and Binary 4-Block Strictly Non-LC-CSS qLDPC Codes with Dual-ISA Exact Distance Certificates

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25448897.svg)](https://doi.org/10.5281/zenodo.25448897)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20(Init%20only)-1B3B6F.svg)](lean/w7-local-pair/lean-toolchain)

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID: [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205))  
**Version:** `1.1.1` (December 20, 2026) · **Zenodo DOI:** [`10.5281/zenodo.25448897`](https://doi.org/10.5281/zenodo.25448897) (Concept DOI: [`10.5281/zenodo.25440582`](https://doi.org/10.5281/zenodo.25440582))  
**Paper:** [`paper/main.pdf`](paper/main.pdf)  
**Scope & Priority:** Strictly non-LC-CSS prime-qudit (`GF(3)`, `GF(5)`) and binary (`GF(2)`) 4-block quantum LDPC stabilizer codes with **dual-ISA (`x86_64 == aarch64`) exact branch-and-bound distance certificates** and **pure-`Init` Lean `4.37.0` algebraic non-LC-CSS obstruction libraries**. Practical circuit-level decoding is outside this release; no code-table claim is made. **Priority is unassessed** (dated December 20, 2026 comparison).

---

## Certified Codes & Mandatory Side-by-Side Comparison with Yu et al. (`arXiv:2612.29199`)

Binary `w = 8` codes here are **not** parameter-frontier claims and are **never** benchmarked solely against the 2024 `w = 6` Gross code (`12.0`, Bravyi et al. `doi:10.1038/s41586-024-07107-7`). They are tabulated directly alongside Yu, Chen, Cao, & Zhang (`arXiv:2612.29199`, Dec 17, 2026, binary-only). The genuine contributions here are: (1) **exact dual-ISA exhaustive BnB lower-bound certification**, (2) **strictly non-LC-CSS prime-qudit (`GF(3)`, `GF(5)`) constructions** where Yu et al. has no comparator and published qudit qLDPC baselines (`arXiv:2510.06495`, `arXiv:2602.04443`, `arXiv:2611.15952`) are CSS, and (3) **pure-`Init` Lean `4.37.0` algebraic non-LC-CSS obstructions**.

| Code / Source | Field `q` | `w` | Parameters `[[n, k, d]]_q` | `k d^2 / n` | Verification / Context |
|---|---:|---:|---|---:|---|
| **`C56-A`** | `3` | `8` | `[[224, 56, 13 <= d <= 16]]_3` | `42.25..64.00` | Dual-ISA BnB `2.597B` `d <= 12` nodes + verified wt-16 logical |
| **`C43-A`** | `3` | `8` | `[[172, 43, 13]]_3` (exact) | **`42.25`** | Dual-ISA BnB `3.458B` `d <= 12` nodes (`13/13` `x86 == arm`) + wt-13 wit |
| **`P3W8`** | `3` | `8` | `[[140, 35, 12]]_3` (exact) | **`36.00`** | Dual-ISA BnB `12.896B` `d = 11` nodes (`7/7` `x86 == arm`) + wt-12 wit |
| **`P5W8`** | `5` | `8` | `[[140, 35, 10 <= d <= 12]]_5` | `25.00..36.00` | Dual-ISA BnB `5.447B` `d = 9` nodes (`6/6` `x86 == arm`) + wt-12 wit |
| **`C121-W7-EVEN`** | `3` | `7` | `[[121, 10, 15 <= d <= 18]]_3` | `18.60..26.78` | Dual-ISA BnB `1.148T` `d = 14` nodes + Lean `w7-local-pair` |
| Yu et al. (`arXiv:2612.29199`) | `2` | `8` | `[[248, 64, 16]]_2` | `66.06` | Published binary SGA non-CSS + circuit-level decoding |
| Yu et al. (`arXiv:2612.29199`) | `2` | `8` | `[[240, 62, 15]]_2` | `58.12` | Published binary SGA non-CSS (strictly dominates `T240`) |
| **`R256`** | `2` | `8` | `[[256, 65, 12]]_2` (exact) | `36.56` | Dual-ISA BnB `17.44M` `d <= 11` nodes + wt-12 wit |
| **`T240`** | `2` | `8` | `[[240, 62, 11]]_2` (exact) | `31.26` | Dual-ISA BnB `4.80M` `d <= 10` nodes (dominated by Yu `(240,62,15)`) |
| **`T256`** | `2` | `8` | `[[256, 66, 10]]_2` (exact) | `25.78` | Dual-ISA BnB `736.7K` `d <= 9` nodes + wt-10 wit |

## Reproducing Locally

```bash
sha256sum --strict -c SHA256SUMS
python3 repro/verify_all.py
```

## What's New in `v1.1.1` (Full Publication-Grade Manuscript)

- Upgraded `paper/main.pdf` from the initial 2-page release note to a complete publication-grade manuscript covering:
  - Full symplectic definitions, 4-block cyclic/bivariate generator specifications, and explicit verified logical witnesses;
  - Complete formal theorem statements and proof architectures for all three pure-`Init` Lean `4.37.0` non-LC-CSS obstruction libraries (`lean/bivariate-4block/`, `lean/qudit-4block/`, `lean/w7-local-pair/`);
  - Weight-by-weight dual-ISA exact BnB exclusion curves (`C43-A` $D = 5 \dots 12$ `3.46B` nodes, `C56-A` $D = 5 \dots 12$ `2.60B` nodes with full 11-range shard breakdown, `P3W8` `12.90B` nodes, `C121-W7-EVEN` `1.15T` nodes);
  - Full dual-ISA non-CSS $\mathbb{F}_2/\mathbb{F}_3$ BP+OSD-CS-2 code-capacity depolarizing tables (`69/69` exact points, rotated surface calibration, qutrit crossing $p \approx 0.12$–$0.13$) and depth-9 hook-aware phenomenological & SI1000 circuit-level tables (`50/50` dual-ISA common points, explicit single-ISA flags, and `r1` surface-code orientation failure-reversal disclosure).

## `v1.1.1` Reproducibility Fix & Three-Tier Evidence Separation

- **All `9 / 9` Tight Logical Witnesses Bundled & Verified:** Updated `data/qudit4blk_codes.json` (`P3W8=12`, `P5W8=12`, `P3W6=8`, `P5W6=8`) and `data/bivariate_2d_codes.json` (`R256=12`, `T240=11`, `T256=10`) with the exact dual-ISA verified tight witnesses matching `paper/main.pdf`, and upgraded `repro/verify_all.py` to check **every** `w = 6` and `w = 8` code + witness (`9 / 9`).
- **Complete C++20 Engine Sources Bundled in `SHA256SUMS`:** Added `src/qudit4blk_bnb_isd.cpp`, `src/bivariate_bnb_isd.cpp`, `src/noncss_bposd_codecap.cpp`, and `src/noncss_bposd_circuit.cpp`.
- **Explicit Three-Tier Separation:**
  1. **Formally Proved (`lean/`):** Commutation identities and local-Clifford non-CSS obstructions checked in pure-`Init` `Lean 4.37.0` (`leanchecker --fresh`).
  2. **Computationally Certified (`data/`, `repro/verify_all.py`, `src/*_bnb_isd.cpp`):** Exact $k$, strict non-LC-CSS rigidity, tight logical witnesses (`9/9` checked in `< 1 s`), and dual-ISA exact BnB distance exclusions.
  3. **Simulated Performance (`src/noncss_bposd_*.cpp`):** Finite-shot code-capacity and depth-9 phenomenological/SI1000 BP+OSD logical error rates with $95\%$ Wilson CIs.
