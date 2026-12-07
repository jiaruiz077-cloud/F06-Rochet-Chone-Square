# Independent Mathematical & Semantic Audit of PRO-OPEN-1 (§4.4) and PRO-OPEN-2 (§4.5)

**Audit Scope**: Full source-level mathematical and semantic review of GPT-6 Pro's two complete LaTeX proofs (`F06_Upper_Boundary_Closure.tex`, 540 lines; `F06_Northeast_Poisson_Disk.tex`, 318 lines) prior to formalization, compared against their additive Wave-24 Lean 4.36.0 implementations in `F06FormalEconLab`.

**Governance & Integrity Boundary**:
- Both complete LaTeX manuscripts were read line-by-line (not summarized from third-party notes).
- All 30 frozen `v7` modules (`V7_FROZEN_SHA256`), `F06Formal`, `v1.0-rc2`, and `v1.0-rc3` remain unmodified.
- Private storage URLs discovered in `F06_Upper_Boundary_Closure.tex` (lines 519–523) and `F06_Northeast_Poisson_Disk.tex` (line 317) were flagged and scrubbed from the public release LaTeX/PDF copies (`paper/pro_closures/`).
- No original mathematical claim was weakened by shifting conclusions into opaque fields or weakening hypotheses beyond explicit documented external analytic interfaces.

---

## 1. PRO-OPEN-1 (§4.4 Upper-Boundary Closure): `F06_Upper_Boundary_Closure.tex`

### 1.1 Mathematical Route Audited
Pro's §4.4 closure eliminates the two remaining structural gaps from earlier waves:
1. **`hUpperSlope` derivation from true 2D Rochet–Choné minimality** (rearrangement without `C^{1,1}` circularity):
   - Inverts coordinates via `x = (1 - y₁, 1 - y₂)` (`unitFlipHomeo`), turning `v(y) - v(x) ≤ (a + 1)((y₁ - x₁) + (y₂ - x₂))` into non-negativity of a shifted inward potential and monotone slice sorting (`sliceSort1`) along `x₁` fixing `x₂`.
   - Applies Pólya–Szegő slice rearrangement: `sliceSort1` preserves 1D Lebesgue slice sublevel measures (`sliceSort1_minkowski_fiber_inclusion`), preserves convex affine obstacles (`sliceSort1_preserves_affine_obstacle`), leaves linear utility terms invariant, and does not increase directional variation/energy (`PolyaSzegoSliceRearrangement`). Clamping or exceeding the upper-slope envelope is shown suboptimal against the rearranged competitor (`ch44_hUpperSlope_of_rearrangement`).
2. **Real 4-quadrant even reflection (`evenReflect_real_integral_minimality`)**:
   - Extends `w` across `(-1, 1)²` via explicit coordinate-sign reflections (`signReflectHomeo s₁ s₂`) rather than abstract dummy reflection functionals.
   - Proves exact volume decomposition `reflectedEnergyD_eq_sum_four_quadrants` via Lebesgue Haar/measure preservation (`volume_preserving_unitFlip` and `signReflectHomeo`), ensuring reflected Dirichlet integrals equal `4 ×` the original square integral.
3. **Single-Witness Concrete Affine Lift, True Boundary Integral & Sharp `128(3 + 2a/d)` Bound**:
   - Earlier Wave-23 formalizations allowed abstract existential witnesses between the boundary length estimate, the Gaussian-Green interface, and the quadratic growth constant (`16000`).
   - Pro's proof uses the **single concrete affine lift** `w_ℓ(y) = W(y) - ℓ(y)` touching `W` cleanly at `y₀` (`liftSection W P ℓ`), tying the level-set volume `|U_δ|`, boundary trace length (`concrete_boundary_length_le_two_vol`), `Ch44GaussGreenInterface` (`ch44_instantiate_gaussGreenInterface`), and Campanato quadratic growth (`ch44_sharp_quadratic_growth_128`) to the exact same witness.
   - Derives the tightened quadratic coefficient **`128 * (3 + 2 * a / d)`**, matching the sharp bound in `F06_Upper_Boundary_Closure.tex` rather than the coarse `16000` bound.
   - Binds the resulting Lipschitz limit vector field directly to the actual Fréchet derivative `HasFDerivAt` of `v` (`ch44_upper_boundary_c11_fderiv_sharp`, `ch44_upper_boundary_c11_fderiv_of_ch2OriginalModel`).

### 1.2 Independent Verification Verdict for PRO-OPEN-1
| Criterion | Mathematical Check | Lean Module & Identifier | Verdict |
| :--- | :--- | :--- | :--- |
| Minimizer grounding on `Ch2OriginalModel` (`a > 0`) | `v ≥ 0`, convex, symmetric, monotone, Lipschitz | `Ch4_4.RearrangementAndIntegralClosure` (`Ch44MinimizerAt.ofCh2OriginalModel`) | **Verified** |
| Measure-preserving inward flip & 1D slice rearrangement | Affine obstacle preserved; slope bound proved | `Ch4_4.RearrangementAndIntegralClosure` (`inwardTransform_energy_eq`, `ch44_hUpperSlope_of_rearrangement`) | **Verified** |
| True 4-quadrant reflected Bochner integral minimality | Exact 4-quadrant sum equality on `(-1,1)²` | `Ch4_4.RearrangementAndIntegralClosure` (`reflectedEnergyD_eq_sum_four_quadrants`, `evenReflect_real_integral_minimality`) | **Verified** |
| Unified concrete affine lift & boundary length bound | Single witness `(ℓ, δ)` shared across all inequalities | `Ch4_4.ConcreteAffineLiftAndC11Closure` (`concrete_affine_lift_witness`, `concrete_boundary_length_le_two_vol`) | **Verified** |
| Real square Gauss–Green interface instantiation | Instantiates `Ch44GaussGreenInterface` without stub | `Ch4_4.ConcreteAffineLiftAndC11Closure` (`ch44_instantiate_gaussGreenInterface`) | **Verified** |
| Sharp `128(3 + 2a/d)` quadratic growth & `HasFDerivAt` | Vector field equals real Fréchet derivative of `v` | `Ch4_4.ConcreteAffineLiftAndC11Closure` (`ch44_sharp_quadratic_growth_128`, `ch44_upper_boundary_c11_fderiv_of_ch2OriginalModel`) | **Verified** |

**Explicit Remaining Analytic Package (`Ch44SquareFTCAndSliceAnalysis`, `PolyaSzegoSliceRearrangement`)**:
- The slice Fubini / coarea 1D integration-by-parts identities on open convex sublevel sets (`{w_ℓ < δ}`) and Pólya–Szegő directional energy monotonicity sit cleanly in typed analytic structure packages (`PolyaSzegoSliceRearrangement`, `Ch44SquareFTCAndSliceAnalysis`) rather than global axioms, preserving complete transparency of what Mathlib-level measure-theoretic machinery is assumed vs. mechanized.

---

## 2. PRO-OPEN-2 (§4.5 Northeast Poisson Disk Closure): `F06_Northeast_Poisson_Disk.tex`

### 2.1 Structural Independence Requirement
A core mathematical danger in earlier drafts was accidental circularity: using §4.4 upper-edge `C^{1,1}` (`0 < a`, bound `128(3 + 2a/d)`) inside §4.5 (`a ≥ 0`, including the zero-cost limit `a = 0`).
- **Audit result**: Pro's `F06_Northeast_Poisson_Disk.tex` proof does **not** invoke §4.4 upper-edge `C^{1,1}`. Instead it works for **all `a ≥ 0`** directly from `Ch45MinimizerAt a` using:
  1. Explicit hinge-cap competitor perturbations `capPerturb c₀ p z n ε` on `unitBoundary`,
  2. Published Rochet–Choné / McCann–figalli–Rochet–Zanetti (MRZ) interior regularity and strict convexity (`hMRZ_subsingleton`), and
  3. Complex-analytic Weyl reflection + holomorphic quarter-turn symmetry.
- **Lean enforcement**: `F06FormalEconLab.Ch4.NortheastPoissonDiskClosure` imports `Ch4.NortheastDiskCore`, `Ch4.ProOpen2NEDiskClosures`, `Ch2.VariationalGrounding`, and Mathlib `IteratedDeriv.Defs`. Its transitive import graph has **zero** overlap with `{Ch4_4.LocalC11Core, Ch4_4.LocalC11Closures, Ch4_4.ProOpen1Closures, Ch4_4.RearrangementAndIntegralClosure, Ch4_4.ConcreteAffineLiftAndC11Closure}` (enforced programmatically in `scripts/audit_all_axioms.py`).

### 2.2 Step-by-Step Mathematical Audit of PRO-OPEN-2
1. **Hinge-Cap Competitor & Boundary Contact Exclusion (`ch45_cap_competitor_strict_boundary_flux`, `ch45_upper_wall_contact_lemma`)**:
   - Constructs `P(y) = c₀ + p₁y₁ + p₂y₂ + (3/2) max((y - z)·n + ε, 0)²` near a boundary contact point `z ∈ ∂Q` with slope `p ∈ (a, a+1)²`.
   - Proves `div(g) = 3` (`3(n₁² + n₂²) = 3` for unit normal `n`) wherever `v < P`. By `hIBP_MaxPerturb`, `J(max(v, P))` cannot beat `J(v)` unless boundary fluxes cancel, yet every edge integrand `(gᵢ - (a+1))·(H - v)₊` or `(a - gᵢ)·(H - v)₊` is nonnegative and strictly positive on the cap near `z`, producing `0 < fluxSum` (`Mmin.hZeroGradRigidity` rules out zero Dirichlet difference since `H(y₀) ≤ v(y₀)` at opposite strip point while `v(z) < H(z)`).
   - Edge-case check: Carefully handles boundary contact corners via interior perturbation strip `(y₀ - z)·n ≤ -1`. Valid for all `a ≥ 0`.
2. **Open Product Square Uniqueness (`ch45_open_product_unique_interior_singleton`)**:
   - Combines boundary contact exclusion with `hMRZ_subsingleton` to establish unique singleton contact when `∇v(y) ∈ (a, a+1)²`.
3. **Diagonal Limit & Initial Positive Quarter-Disk (`ch45_diagonal_limit_and_initial_positive_radius`)**:
   - Symmetry `v(y₂, y₁) = v(y₁, y₂)` implies `∇v(t, t) = (q(t), q(t))` (`hF1`, `hF2` directional derivatives agree on `(0, 1)`).
   - Convexity makes `q` monotone (`hqMono`), upper slope keeps `q(t) ≤ a + 1` (`hqUp`), and diagonal range coverage `(a, a + 1)` forces `lim_{t → 1⁻} q(t) = a + 1`. Consequently there exists `r₀ ∈ (0, 1]` with `neQuarterDisk r₀ ⊆ highProductRegion Mmin.v a`, making `neMaxRadius Mmin.v a > 0`.
4. **Saturated East Boundary Height & Signed Measure Localization (`saturatedEastHeight_mono_measurable_and_contact`, `signed_measure_localization_zero`)**:
   - Defines measurable threshold height `s(y₁)` along the saturated east face `{(y₁, 1)}`, proving monotonicity and Borel measurability, plus local vanishing of the localized Neumann/signed measure under symmetric reflection.
5. **Holomorphic Quarter-Turn Cancellation & First-Exit Continuation (`holomorphic_quarter_turn_kills_second_and_third_deriv`, `ch45_first_exit_forces_neMaxRadius_ge_half`)**:
   - **Checked carefully**: Since `h` is holomorphic on `B(0, R)` with `h(i z) = h(z)`, differentiating twice gives `h''(i z) · (-1) = h''(z) ⇒ h''(0) = 0`, and differentiating once more gives `-(h'''(0) · i) = h'''(0) ⇒ (1 + i) h'''(0) = 0 ⇒ h'''(0) = 0`.
   - Schwarz lemma (`traceless_hessian_schwarz_lemma_and_eigenvalue_bound`) yields `‖h''(z)‖ ≤ (3/2)(‖z‖/R)²` for `‖z‖ < R`.
   - If `R < 1/2`, then `δ = 1 - 2R > 0`, radial gradient variation along `[1, z]` inside `neQuarterDisk R` is bounded by `2R < 1`, leaving margin `∇v(z) ≥ (a + δ, a + δ)`.
   - Topologically, for any `y ∈ neQuarterDisk (R + η)` (`η = min((1-R)/2, R/4, δ/6)`), the Euclidean distance to an interior disk point `z` of radius `t₀ = R - η/2` is `< δ/3`. Along the segment `[z, y]`, local `3`-Lipschitz continuity (`‖D²v‖ ≤ 3`) keeps `∇v > a` at the first exit `s* = inf {s ∈ [0,1] | γ(s) ∉ highProductRegion}` (`ch45_first_exit_seg_stays_in_highProd`), contradicting minimality of `s*` and extending `neQuarterDisk (R + η) ⊆ highProductRegion`, contradicting `R = neMaxRadius`!
6. **Critical Onset Upper Bound Bridge (`Ch45NortheastDiskBridgeClosure.lean`)**:
   - Packages smooth diagonal derivatives `(ch45DiagG1, ch45DiagG2)` in `Ch45CriticalDiagonalSmoothness`, proves `1 - ch4UpperBoundL < 1/2` (via `0 < ch4UpperBoundL` proved directly in `Ch2/ThresholdDefs.lean` / `Ch4/NortheastDiskDefs.lean`), instantiates `Ch4NEDiskPDEInterface`, and calls `ch4_onset_upper_bound_of_rochet_chone` to conclude `kappa S ≤ ch4UpperBoundA`.

### 2.3 Remaining External Analytic Inputs (`Ch45PublishedMRZAndWeylInputs`)
- Explicitly isolates the external published inputs from the mechanized proof:
  - Interior `C^{1,1}` smoothness on `unitOpenSquare`,
  - Published MRZ subsingleton interior contact (`affineContactSet` subsingleton when disjoint from `∂Q`),
  - Openness/segment-Lipschitz-`3` of `∇v` on `highProductRegion`, and
  - Existence of the holomorphic Weyl quarter-turn map `h` representing `(h₁₁ - 3/2) - i h₁₂` with radial FTC inside `neQuarterDisk R`.
- None of the above assume `1 / 2 ≤ neMaxRadius` or `R ≠ neMaxRadius`; the continuation lower bound `1 / 2 ≤ neMaxRadius` is genuinely derived inside Lean.
