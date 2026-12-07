# Wave 25 Audit Report: MRZ v4 Correspondence, Ch. 2 Clean Interface, §4.4 & §4.5 Closures (`P0-B/C/D`)

> **Release Candidate**: `v1.0-rc5` | **Receipt**: `formal/verification_receipt_v11_wave25.json` (`scientific_acceptance: NOT_GRANTED`)

## 1. Live MRZ v4 (`arXiv:2412.15505v4`) Statement Audit (`P0-B`)

Direct inspection of `arXiv:2412.15505v4` confirms the exact boundary between unconditional and conditional results cited in F06:
- **Cited Unconditional Results (`B_MRZ_V4_PUBLISHED`)**:
  - **Theorem 1.1**: Partition into zero set $Z$ (positive area or positive boundary length), 1D/lower-dim affine leaves intersecting $\partial\Omega$, and open singleton set with $\Delta v = 3$ and $C^{1,1}_{\mathrm{loc}}$.
  - **Lemma A.1** (*Bound on types of products selected*): Proves $2\sup_{x\in\Omega}|x|$ is an **unconditional** global Lipschitz constant on $\overline{\Omega}$ (does **not** assume $C^1(\overline{\Omega})$ or $C^{1,1}(\overline{\Omega})$).
  - **Theorem A.6, Corollary A.8, Lemma A.10, Lemma 2.1, Propositions 2.3–2.4**: Unconditional BV inner-trace variational disintegration along equivalence classes.
- **Explicitly NOT Assumed**:
  - **Assumption 1** ($u \in C^1(\overline{\Omega})$) and **Theorem 1.5** (square classification conditional on $C^{1,1}(\overline{\Omega})$);
  - Withdrawn MRZ v3 **Theorem 4.1** (retracted in v4 **Remark 1.9** following the $C^{1,1}$ blow-up triangle counterexample).

## 2. Ch. 2 Clean Model Elimination (`Ch2/CleanMRZThresholdClosure.lean`)

`Ch2CleanOriginalModel` eliminates four former wrapper assumptions present in `Ch2OriginalModel`:
1. **`hSymm` (Coordinate Symmetry)** — derived (`clean_symm_of_unique_minimizer`) from `hRCMinimizerUnique`.
2. **`hZeroDiagNbhd` (Diagonal Zero Neighborhood)** — derived (`clean_zeroDiagNbhd_of_mrz_thm1_1_1`) from symmetry + MRZ v4 Theorem 1.1(1) + monotonicity (`hMono`).
3. **`hMRZ_DiagLeafStructure` & `E.Finite`** — constructively replaced (`clean_diag_leaf_structure_two_points`) with the two-point critical diagonal set `{t0, tStar}`, preserving `clean_diagSecondDerivBound` and `unique_critical_threshold_of_clean_mrz`.

## 3. §4.4 Full Rearrangement & Slice $C^{1,1}$ Closure (`Ch4_4/FullRearrangementAndSliceClosure.lean`, `P0-C`)

- **Part C1**: Defines the minimal 3-field 1D structure `Classical1DPolyaSzegoDirichlet` (`hDirichlet`, `hIntegral`, `hL2` on `unitInterval`) with zero 2D or Rochet–Choné assumptions inside it, and proves joint convexity, `ContinuousOn`, `IsLipschitzOnSquare`, nonnegativity, affine obstacle preservation, and Fubini energy transfer to instantiate all **18 fields** of `PolyaSzegoSliceRearrangement` (`polyaSzegoSliceRearrangement_of_classical1D`) and derive `ch44_hUpperSlope_of_classical1D` for all $a \ge 0$.
- **Part C2**: Proves compact sphere maximizer existence (`exists_sphere_maximizer_of_support`), Lemma 7 first-variation Dirichlet energy bound, and Lemma 8b rotated-Fubini Cauchy–Schwarz slice inequality `|S|h² ≤ 128 r² E` plus wall length bound `2|S|/d`, directly instantiating `Ch44SquareFTCAndSliceAnalysis` from generic `Ch44GenericAnalysisInputs` to yield sharp `128(3 + 2a/d)` quadratic support, `HasFDerivAt`, and `2 C_d` Lipschitz gradient estimates (`ch44_upper_boundary_c11_fderiv_sharp_of_classical_inputs`, `ch44_upper_boundary_c11_on_convex_set_of_classical_inputs`).

## 4. §4.5 Mathlib-Only Weyl Disk Closure (`Ch4/WeylHarmonicDiskClosure.lean`, `P0-D`)

- Proves distributional Weyl regularity (`weyl_lemma_harmonicOnNhd_of_weak_harmonic`) using normalized smooth radial mollifiers (`ContDiffBump`) and Mathlib's `HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq` (zero PaperLib, zero uncached Mathlib rebuilds).
- Connects the quarter-disk weak homogeneous Neumann identity (`NeQuarterWeakNeumann`) across upper walls via four-quadrant even symmetrization (`neFoldedH_weakHarmonicOnDisk`).
- Discharges `Ch45PublishedMRZAndWeylInputs.hWeylDisk` via `Ch45PublishedMRZInputsWithoutWeyl.toInputs` and exports `ch45_onset_upper_bound_without_hWeylDisk` ($1/2 \le R_{\max}$ and $a_* < 1.100358$), strictly preserving `ch45_independent_of_ch44_closures = true`.
