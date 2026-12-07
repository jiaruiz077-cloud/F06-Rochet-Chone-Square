# Licensing and Attribution (`F06 v1.0.0` Pre-release)

Dual-license terms confirmed by author **Jiarui Zhang** (Independent Researcher; ORCID [`0009-0007-3220-6520`](https://orcid.org/0009-0007-3220-6520); `jiaruiz077@gmail.com`) apply as follows:

1. **Author-Owned Papers and Figures — Creative Commons Attribution 4.0 International (`CC-BY-4.0`)**
   - Covers `paper/full_monograph.tex`, `paper/full_monograph.pdf`, `paper/short_report.tex`, `paper/short_report.pdf`, `paper/references.bib`, `paper/figures/*`, `paper/original_manuscript_snapshot/Rochet-Chone-research.pdf`, `paper/pro_closures/*`, and F06-specific methodology/audit notes in `methodology/`.
   - License URL: https://creativecommons.org/licenses/by/4.0/

2. **Author-Owned Lean 4 and Python Source Code — Apache License, Version 2.0 (`Apache-2.0`)**
   - Covers `formal/` (Lean `4.36.0` / Lake verification project), `verify_all.py`, `numerical/wave26_repairs/*.py`, original F06 Python verification/replay scripts in `supplements/` and the companion complete reproducibility archive.
   - Full license text: [`LICENSE`](LICENSE) / [`licenses/APACHE-2.0.txt`](licenses/APACHE-2.0.txt).

3. **Third-Party Materials Preserved Under Original Licenses**
   - All third-party software and scholarly dependencies retain their original copyrights and licenses (`THIRD_PARTY_NOTICES.md`):
     - `Mathlib4` (The Lean Community & Microsoft Research / Lean FRO) — `Apache-2.0`.
     - Daniel Lyng's `Econlib` (`Apache-2.0`, Copyright 2026 Daniel Lyng) — adapted in `formal/F06FormalEconLab/Ch4_4/LocalC11Core.lean`.
     - External Python runtime packages (`CPython`, `NumPy`, `SciPy`, `Matplotlib`) — governed by their respective upstream licenses.

4. **Separation of Release & Licensing from Scientific Acceptance**
   - Confirming these licenses (`public_release_authorization: GRANTED`) governs intellectual-property redistribution only. It does **not** grant mathematical certification, peer review, or formal academic acceptance (`scientific_acceptance: NOT_GRANTED`).
