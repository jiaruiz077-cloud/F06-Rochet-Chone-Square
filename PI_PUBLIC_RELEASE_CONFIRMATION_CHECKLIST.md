# Principal Investigator Release Gates & Pre-Review Checklist (`F06 v1.0.0`)

> **Public Release Authorization**: **`public_release_authorization: GRANTED`** (2026-12-08 — public GitHub repository & `v1.0.0` Pre-release authorized as transparently disclosed, non-peer-reviewed AI-assisted research candidate and reproducible software)  
> **Scientific Acceptance Gate**: **`scientific_acceptance: NOT_GRANTED`** (public release authorization is strictly distinct from mathematical certification or peer review)

---

## 1. Completed Confirmations (`public_release_authorization: GRANTED`)
- [x] **Author Identity & Contact**: **Jiarui Zhang** (`Family name: Zhang`, `Given name: Jiarui`), Affiliation: Independent Researcher (独立研究者), ORCID: [`0009-0007-3220-6520`](https://orcid.org/0009-0007-3220-6520), Email: `jiaruiz077@gmail.com`.
- [x] **Dual License & Third-Party Preservation (`LICENSING.md`)**:
  - Standalone papers & author-owned figures/charts (`paper/`): **`CC-BY-4.0`**.
  - Author-owned Lean 4 & Python source code (`formal/`, `verify_all.py`, `numerical/`, `supplements/`): **`Apache-2.0`** (`LICENSE`, `licenses/APACHE-2.0.txt`).
  - Third-party materials (`Mathlib4`, Daniel Lyng's `Econlib` Copyright 2026) retain original Apache-2.0 copyrights & notices (`THIRD_PARTY_NOTICES.md`).
- [x] **O'Brien Clarification & Privacy/Scope Pruning**: Updated abstract and Corollary 7.7 / Theorem 5.2 prose; pruned internal platform/meta-science files from the public tree; passed full history + asset privacy audit (`0` leaks).
- [x] **Public GitHub Repository & `v1.0.0` Pre-Release**: Flipped `https://github.com/jiaruiz077-cloud/F06-Rochet-Chone-Square` to `PUBLIC` and published `v1.0.0` Pre-release with attached paper PDF, clean LaTeX bundle, complete reproducibility archive, and `SHA256SUMS_v1.0.0.txt`.

## 2. Open Gates Remaining After `v1.0.0` Pre-Release (`scientific_acceptance: NOT_GRANTED`)
- [ ] **Comprehensive Human Expert Mathematical Review / Academic Peer Review**: The project has been audited via automated AI reviews, deterministic `Lean 4.36.0` kernel checks (`52` modules, `275` public theorems/lemmas over documented external & paper-proved PDE interfaces), and exact-rational computational replays, **not** by human domain referees.
- [ ] **Zenodo Eligibility & DOI Minting**: Zenodo inclusion eligibility is under separate inquiry; no Zenodo record has been published and no DOI has been assigned or forged.
- [ ] **Preprint / Formal Journal Submission**: No arXiv or journal submission is authorized or performed under this Pre-release.
- [ ] **Human Scientific Certification (`scientific_acceptance`)**: Strictly **`NOT_GRANTED`** until formal human expert review and independent refereeing are completed.
