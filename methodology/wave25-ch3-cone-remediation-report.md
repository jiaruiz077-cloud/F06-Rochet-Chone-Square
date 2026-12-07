# Wave 25 Ch. 3 Free vs. Clamped Cone Remediation & Numerical Cone Audit (`P0-A`)

> **Release Candidate**: `v1.0-rc5` | **Receipt**: `formal/verification_receipt_v11_wave25.json` (`scientific_acceptance: NOT_GRANTED`)

## 1. Mathematical Issue Diagnosed

In earlier Ch. 3 formalization drafts (`v1.0-rc4`), `ch3ConvexGradCone` imposed global nonnegativity and zero-clamping on `swOpenTriangle r`, matching a **clamped zero-trace subcone** $C \subsetneq K$ rather than the manuscript's **free convex-gradient cone**:
$$
K = \overline{\{\nabla u : u \in \mathrm{Lip}([0,1]^2) \text{ convex on } [0,1]^2\}}^{L^2(D_r;\mathbb{R}^2)}.
$$
For instance, the linear convex potential $u(y) = -y_1 - y_2$ has constant gradient $(-1,-1) \in K$ (in the free cone), which violates the clamped/zero-trace constraint.

## 2. Lean 4.36.0 Remediation (`Ch3/ConvexGradientProjectionGrounding.lean`)

1. **Strict Separation (`ch3_negCoordSum_mem_free_not_clamped`)**: Explicitly defines `ch3FreeConvexGradCone` as the $L^2$ closure of restricted gradients of convex Lipschitz potentials (`ch3FreeConvexGradConeLip`) without sign or southwest zero-trace clamping, separately defines `ch3ZeroTraceClampedGradCone`, and proves $K \setminus C \neq \emptyset$ via the witness gradient of $u(y) = -y_1 - y_2$.
2. **True Exterior Energy with Cut Boundary Trace (`ch3ExteriorEnergy`, `ch3ExteriorPotentialEnergy_shift_eq`)**: Incorporates the exact cut boundary integral term $-\frac{|D_r|}{|C_r|}\int_{C_r} u\,d\mathcal{H}^1$ into $E_D(u)$, proving exact quadratic completion $E_D(u) = \frac{1}{2}\|\nabla u - F\|_{L^2(D_r)}^2 + \text{const}$ via `Ch3FreePentagonDivergenceIdentity` / `Ch3FreePentagonDivClass`.
3. **Closed Convexity & Economic Minimizer Projection**: Proves existence and uniqueness of the Hilbert-space cone projection onto any closed convex cone (`exists_unique_isConeProjection_of_isClosed_convex`), instantiates it for `ch3FreeConvexGradCone`, binds the shifted economic minimizer `U` (`ch3_economicU_minimizes_exteriorEnergy_and_isConeProjection`), and proves the reference $r=1/8$ projection theorem (`ch3_reference_cut_fifth_economicU_isConeProjection`).

## 3. Numerical Cone-Validity Audit (`numerical/numerical_cone_audit.json`)

Every active exact-rational certificate branch in `numerical/` was audited programmatically against the free vs. clamped cone semantics:
- **`round1` (`numerical/round1`)**: Uses free convex-gradient cone $K_{1/2}$ ($u|_{C_{1/2}}=0$ valid in $K_{1/2}$; dual satisfies `on_cut` normal flux $=0$ and stream trace $=0$ $\implies \xi \in K_{1/2}^\circ$) and the corrected Moreau gap bound `gap/2 - residual/4 <= (moreauGapSq - 2<g,xi>)/4` (`all_requested_witnesses_passed = true`).
- **`peeling_clean` (`numerical/peeling_clean`)**: Uses free polar witnesses (`polar-base.json`, `R0-E0`, `M0+V0`, `N0-T`) on the Moreau ball and evaluates `signed_primal_radial_mix_result` strictly via clamped paired null score $M(f,g,z) + 2D > 0$.
- **`stage8_bundle` (`numerical/stage8_bundle`)**: Evaluates clamped flat-cut stream duals ($z \in C_c^\circ$, `open_cut = True`) strictly via paired null score $M(f,g,z) \le -2\|p-m\|^2$ (`excludes_fixed_stress_and_primal = true`).
- **Audit Count**: **`0` invalid certificates** across all branches.

## 4. Formalization Boundary

`Ch3FreePentagonDivergenceIdentity` (`hDiv`) encapsulates classical Green/divergence integration by parts with cut boundary trace (`A_CLASSIC_TEXTBOOK`), and `ch3FreeConvexGradCone` closes gradients of whole-square Lipschitz convex potentials in $L^2(D_r)$ (whose equivalence to arbitrary $H^1(D_r)$ convex potentials follows from standard interior dilation + trace approximation, classified as `C_FORMALIZATION_INFRASTRUCTURE`).
