# Release Architecture: Lightweight GitHub Source Repository vs. Complete Archival Package (`F06 v1.0.0`)

The F06 release engineering separates the lightweight GitHub source/verification repository (`jiaruiz077-cloud/F06-Rochet-Chone-Square`, currently **private**) from the complete rational-certificate archival package (`f06_v1_0_0_zenodo_candidate_20261208.zip`). Zenodo eligibility is under separate inquiry; no DOI has been minted or claimed.

## 1. Two-Tier Split Summary

| Distribution Tier | Verification Entrypoint | Contents & Measured Footprint |
| :--- | :--- | :--- |
| **Tier 1: Lightweight GitHub Source Repository** (`f06_v1_0_0_github_source_20261208.zip`) | `python3 -B verify_all.py --mode source` & `--mode lean` | `formal/` (52 Lean modules + `v12` receipt), `paper/` (`full_monograph.pdf` `29` pp., `short_report.pdf` `9` pp., companion closures, LaTeX, figures, snapshot), sanitized F06 `methodology/` records (`15` files), `supplements/`, `numerical/` lightweight scripts/receipts (`wave26_repairs/`, `numerical_cone_audit.json`, `requirements.lock.txt`, `PUBLIC_DERIVATIVE_PROVENANCE.md`), root metadata/licenses (`LICENSE`, `LICENSING.md`, `CITATION.cff`, `.gitattributes`), `.github/workflows/verify.yml`, `.gitignore`, and `MANIFEST_GITHUB_SHA256.json`. Measured content: **`175` files** (`174` hashed in `MANIFEST_GITHUB_SHA256.json`). |
| **Tier 2: Complete Archival Package** (`f06_v1_0_0_zenodo_candidate_20261208.zip`) | `python3 -B verify_all.py --mode fast` & `--mode numerical` (`--full-ancestry`, `--with-round4-anchor`, `--include-heavy`) | Full Tier 1 source tree **plus** all **5 heavy numerical dataset directories** (`606` files totaling **`200,306,779` bytes / `191.03 MiB`** uncompressed) and full `MANIFEST_SHA256.json`. Total archival tree: **`782` files** (`781` entries hashed inside `MANIFEST_SHA256.json`). |

## 2. Breakdown of the 5 Heavy Numerical Directories Excluded from GitHub (`.gitignore`)

All large triangulations, rational certificate meshes, nested Stage 6/7 ZIPs, and historical recovery blobs live inside the following five subdirectories under `numerical/` (excluded from GitHub via `.gitignore` and preserved in the full archival deposit):

| Directory | Files | Uncompressed Bytes | Uncompressed MiB | Role |
| :--- | ---: | ---: | ---: | :--- |
| `numerical/round1/` | `56` | `27,590,020` | `26.31 MiB` | Round 1 `43/80 < S_* < 31/50` triangulation & primal/dual certificates |
| `numerical/stage8_bundle/` | `350` | `107,879,071` | `102.88 MiB` | Stage 6/7/8 Core & Poisson stream certificates, repaired hinges, logs |
| `numerical/peeling_clean/` | `45` | `25,438,196` | `24.26 MiB` | Self-contained paid-prefix peeling inputs (`0.57634877 -> 0.57635535`) |
| `numerical/historical_recovery/` | `150` | `39,316,110` | `37.49 MiB` | Full-ancestry replay (`149/149` public `PACKAGE_SHA256.txt`, `145/149` byte-identical to private `a77772f7...`) |
| `numerical/round4_anchor/` | `5` | `83,382` | `0.08 MiB` | Round 4 Core anchor metadata (`replay-plan.json`, `strip.json`, `secant-directed.json`, sanitized `README.md`) |
| **Total Excluded from GitHub** | **`606`** | **`200,306,779`** | **`191.03 MiB`** | **Preserved in complete archival deposit** |

## 3. Verification Modes Across Scenarios

1. **Bare GitHub Checkout (`--mode source` & `--mode lean`)**: Verifies `MANIFEST_GITHUB_SHA256.json`, `30/30` frozen `v7` modules, `52` Lean module invariants + `--skip-axioms` (and full `lake build` + `275/275` `#print axioms` in `--mode lean`), PDFs/figures, saved Wave 26 receipts, `profit_code`, and the non-empty `--output` directory negative-control guard on `run_historical_recovery.py`. Calling `--mode fast` or `--mode numerical` on a bare checkout exits non-zero cleanly with hydration instructions.
2. **Hydrated GitHub Checkout (Manual Copy or CI `full-zenodo-numerical-replay`)**: Copying the 5 `numerical/*` directories and `MANIFEST_SHA256.json` from the complete archive into a bare GitHub checkout enables full `--mode fast` and `--mode numerical` (`--full-ancestry`, `--with-round4-anchor`, `--include-heavy`) replays.
3. **Complete Archival Deposit**: Supports all modes (`--mode source`, `--mode fast`, `--mode lean`, `--mode numerical`) natively out of the box.
