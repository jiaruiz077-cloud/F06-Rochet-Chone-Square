# Principal Investigator Confirmation & Public Release Gate (`F06 v1.0.0`)

> **Current Formal Gate Status**: **`scientific_acceptance: NOT_GRANTED`**  
> Author attribution, dual licensing, and **private** GitHub repository upload have been confirmed by the PI. Confirming author metadata, licensing, or uploading to a **private** GitHub repository does **not** grant mathematical acceptance or authorize public release, GitHub Release publication, Zenodo DOI minting, or journal/preprint submission.

---

## 1. Confirmed Author Metadata & Licensing (Private Pre-Release Ready)
- [x] **Author Identity & Contact**: **Jiarui Zhang** (`Family name: Zhang`, `Given name: Jiarui`), Affiliation: Independent Researcher (独立研究者), ORCID: [`0009-0007-3220-6520`](https://orcid.org/0009-0007-3220-6520), Email: `jiaruiz077@gmail.com`.
- [x] **Target GitHub Repository (Private)**: `https://github.com/jiaruiz077-cloud/F06-Rochet-Chone-Square` (`PRIVATE` pre-release repository; pushed without altering visibility or publishing a Release).
- [x] **Dual License & Third-Party Preservation (`LICENSING.md`)**:
  - Standalone papers & author-owned figures/charts (`paper/`): **`CC-BY-4.0`**.
  - Author-owned Lean 4 & Python source code (`formal/`, `verify_all.py`, `numerical/`, `supplements/`): **`Apache-2.0`** (`LICENSE`, `licenses/APACHE-2.0.txt`).
  - Third-party materials (`Mathlib4`, Daniel Lyng's `Econlib` Copyright 2026) retain original Apache-2.0 copyrights & notices (`THIRD_PARTY_NOTICES.md`).
  - *Note*: Confirming licenses covers redistribution rights only and does **not** constitute mathematical sign-off or public authorization.
- [x] **O'Brien Formulation Clarification & Scope Pruning**: Updated abstracts and Corollary 7.7 / Theorem 5.2 prose distinguishing O'Brien normalized profit remainder $\Xi(r) = (\Pi(a)-a^2)/r = \frac{\log r}{4r} + O(r^{-1})$ and profit excess $\Pi(a)-a^2 = \frac{1}{4}\log a + O(1)$ alongside served-buyer deadweight loss $D(a) = \frac{1}{4}\log a + O(1)$ (without changing any mathematical theorem); removed internal EconLab platform / meta-science files from the public repository tier.

## 2. Pending Human Sign-Off Required BEFORE Any Public Release (`NOT_GRANTED`)
- [ ] **Comprehensive Human Expert Mathematical Review / Academic Peer Review**: The project has been audited via automated AI reviews, deterministic `Lean 4.36.0` kernel checks (`52` modules, `275` public theorems/lemmas over documented external & paper-proved PDE interfaces), and exact-rational computational replays, **not** by human domain referees.
- [ ] **Zenodo Eligibility & Archive Minting**: Zenodo inclusion eligibility is under separate inquiry; do **not** publish Zenodo records (`release-objects/software-zenodo.json`, `release-objects/paper-zenodo.json`) or mint/backfill DOIs until explicitly confirmed and authorized.
- [ ] **Conflict-of-Interest / Submission Declarations**: Finalize any target-journal formatting, funding/COI disclosures, and proofs prior to preprint/journal submission (`f06_v1_0_0_paper_submission_20261208.zip`).
- [ ] **Explicit Written Public-Release Authorization**: Required before making `jiaruiz077-cloud/F06-Rochet-Chone-Square` public, publishing the `v1.0.0` GitHub Release, publishing Zenodo records, or flipping `scientific_acceptance: NOT_GRANTED`.
