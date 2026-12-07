# F06 `v1.0.0` Pre-Release Preparation Notes

> **Status**: Pre-Release Repository & Archive (`v1.0.0`, derived from frozen private `v1.0-rc6` `5ea8b11a...`) | **Scientific Acceptance Gate**: `scientific_acceptance: NOT_GRANTED`  
> **Research Freeze**: Scientific R&D is formally frozen (zero new theorems, Lean modules, or numerical optimization searches). Public release, GitHub Release publication, Zenodo DOI minting, and journal submission remain blocked pending explicit human authorization (`PI_PUBLIC_RELEASE_CONFIRMATION_CHECKLIST.md`).

## Summary of `v1.0.0` Final Release Preparation Updates

1. **Confirmed Author Attribution, Licensing & Metadata (`2026-12-08`)**:
   - Populated confirmed sole human author **Jiarui Zhang** (Independent Researcher, ORCID `0009-0007-3220-6520`, `jiaruiz077@gmail.com`) and private repository URL `https://github.com/jiaruiz077-cloud/F06-Rochet-Chone-Square` across `paper/full_monograph.tex`, `paper/short_report.tex`, `README.md`, `CITATION.cff`, `.zenodo.json`, `release-objects/software-zenodo.json`, `release-objects/paper-zenodo.json`, and `methodology/limitations.md`.
   - Added root `LICENSE` (Apache-2.0) and `LICENSING.md` documenting dual licensing (**CC BY 4.0** for standalone papers and author-owned figures; **Apache 2.0** for author-owned Lean 4 and Python source code) while preserving third-party Apache-2.0 notices (`Mathlib4`, Daniel Lyng's `Econlib`). No unconfirmed Zenodo DOI or grant funding is claimed.
2. **Research Transparency & O'Brien Prose Refinement (`paper/`, `README.md`)**:
   - Explicitly documented human–AI roles, `52`-module / `275`-theorem Lean kernel scope over typed external/PDE interfaces, absence of human expert peer review, and non-certification boundaries.
   - Clarified in abstracts and Corollary 7.7 / Theorem 5.2 prose the distinction between O'Brien normalized profit remainder $\Xi(r) = (\Pi(a)-a^2)/r = \frac{\log r}{4r} + O(r^{-1})$, logarithmic profit excess $\Pi(a)-a^2 = \frac{1}{4}\log a + O(1)$, and served-buyer deadweight loss $D(a) = \frac{1}{4}\log a + O(1)$ without altering any mathematical theorem.
3. **Standalone Repository Scoping & Cross-Platform Git Integrity**:
   - Pruned internal platform-wide empirical registries, telemetry histories, and internal formal-track logs (kept privately inside frozen `v1.0-rc6`), retaining all F06-specific formal code, numerical verifiers, papers, and evidence-boundary/mathematical audits (`175` GitHub source-tier files; `782` complete archive files).
   - Added `.gitattributes` (`* -text`) so frozen `v7` CRLF Lean modules and manifest SHA-256 checksums remain byte-identical between Windows and Linux CI (`ubuntu-latest`).
4. **Prior `v1.0.0` Engineering Fixes Carried Forward**:
   - Preserves `run_historical_recovery.py` non-empty `--output` protection (`exit 2`), `verify_wave26_certificates.py` `pure_stdlib_runtime: true`, `P5` link scrubbing across `historical_recovery/` (`149/149` public `PACKAGE_SHA256.txt`) and `round4_anchor/`, and two-tier GitHub/Zenodo verification modes (`verify_all.py`).
