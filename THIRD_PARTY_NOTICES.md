# Third-Party Notices & Redistribution Attribution

This archive incorporates or interfaces with the following third-party software and scholarly materials. Their original copyright and licensing terms remain strictly preserved and are **NOT** overridden by any license chosen for original F06 files:

1. **Econlib (`danlyng/Econlib`)**
   - **Author / Copyright**: Copyright 2026 Daniel Lyng
   - **License**: Apache License, Version 2.0 (see `licenses/APACHE-2.0.txt`)
   - **Where Used**: `formal/F06FormalEconLab/Ch4_4/LocalC11Core.lean` adapts the Cauchy–Schwarz interval-integral lemma (`integral_mul_sq_le_mul_sq`) from `Econlib/Math/MeasureTheory/CauchySchwarz.lean` (Lean v4.29.0) to Lean v4.36.0.
   - **Redistribution Requirement**: Downstream distributions of `formal/` MUST retain the Apache-2.0 license notice and state that `LocalC11Core.lean` contains modified/adapted code from `Econlib`.

2. **Lean 4 & Mathlib4**
   - **Authors**: The Lean Community & Microsoft Research / Lean FRO
   - **License**: Apache License, Version 2.0
   - **Where Used**: `formal/` imports `Mathlib` v4.36.0 (`lean-toolchain`: `leanprover/lean4:v4.36.0`). Note that `Mathlib` binary `.olean` packages are referenced externally via `lean-toolchain` and are NOT bundled verbatim inside this source distribution.

3. **Python Ecosystem (`CPython` standard library; optional `NumPy`, `SciPy` for Stage 5–8 numerical optimization scripts)**
   - External runtime dependencies used only in `numerical/` verification/replay scripts and listed in lockfiles; not redistributed inside this repository.
