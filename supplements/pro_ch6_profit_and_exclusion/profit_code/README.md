# Exact profit certificates for the continuous F06 square

Run from this directory under Python 3.10 or later. All verification uses the standard library.

    python verify.py a0_n12.json a001_n12.json a05_n12.json

Expected results (lower endpoints rounded down and upper endpoints up):

    Analytic corrected gap F(1/100)-F(0) > 1/800000
    a0_n12.json  a=0  continuum profit [0.176521608, 0.197364338]
    a001_n12.json  a=1/100  continuum profit [0.181805833, 0.203323376]
    a05_n12.json  a=1/2  continuum profit [0.634044868, 0.672975899]
    Benchmark B(1/100)-B(0) [0.005510027, 0.005510289]
    Independent level-enclosure corrected gap [-0.021068794, 0.021291740]

The signed gap in the last line visibly overlaps zero. The independent numerical level bounds do not certify that sign. The first line verifies the rational constants in the separate analytic proof in the supplement; the analytic proof supplies the strict inequality. No numerical threshold improvement is claimed.

## Candidate and certificate format

Each JSON has the rational shift `a`, square grid size per axis `n`, common positive integer denominator, candidate triples `planes`, and triples `dual`. A plane triple specifies its two slopes and intercept over that denominator. The verifier adds the zero outside option, takes the maximum of all planes and rationally clips each active polygon. Ties between distinct slopes have area zero. The integrand is constant on each buying polygon and the exact areas must sum to one.

The pair of indices in a dual triple is ordered, starting at zero in row-major order. For a nonnegative integer multiplier r_ij the verifier increases the common denominator from d to D=max(d,n² max_i[inflow_i − outflow_i]), making every balance at most 1/n². The λ_ij=r_ij/D then satisfy the finite IC quadratic-program dual conditions. Summing the squared residual upper bound from the supplement, plus exactly 1/(12n²) for variation within the continuous cells, upper-bounds continuum profit. No optimizer status flag is used by the verifier.

To enclose the benchmark increment the code brackets square roots by integer square root at 12 decimal places and uses 512 monotone cells to integrate β(a). All internal computations and the outward presentation of the endpoints are rational.

## Optional regeneration

Candidate search used Python with NumPy and SciPy 1.17.0/HiGHS. Sample commands:

    python generate.py 0 12 a0_n12.json
    python generate.py 1/100 12 a001_n12.json
    python generate.py 1/2 12 a05_n12.json

The candidate search replaces each separable quadratic cost in a finite relaxation by supporting tangents. Its output is rounded primal planes and nonnegative IC multipliers for independent verification. Search can return different optimal bases across solver versions. An additional 6 × 6 zero-shift candidate is included and can be checked with `python verify.py a0_n6.json`. The exact verification is independent of the search and of its termination criteria.

## Equal-bundle profits and the permanent menu premium

Run the following checks separately.

    python premium.py a0_n12.json
    python premium.py a05_n12.json
    python premium.py a2_n12.json

The program encloses the one-dimensional optimum using monotone Darboux sums with exact triangular cell probabilities and rational outward rounding. It combines those enclosures with the rational continuum-profit bounds. The third run gives full profit [4.661836008, 4.766711603], equal-bundle profit [4.634995467, 4.635296465], and a gap [0.026539544, 0.131716135]. Taking account of monotonicity and the second run raises the lower endpoint of the plateau interval to 0.032135382. The analytical fact that a=2 is above onset is an input from F06 Chapter 2.
