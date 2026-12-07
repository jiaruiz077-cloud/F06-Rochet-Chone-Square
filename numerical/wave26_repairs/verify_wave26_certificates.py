#!/usr/bin/env python3
"""Pure-stdlib Wave 26 exact rational verifier for Stage 8 hinge norm repair, open-cut negative control, and NE-disk cross-checks."""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import json
from math import isqrt
from pathlib import Path
import sys
import types


def area_shoelace(poly: list[tuple[Q, Q]]) -> Q:
    if len(poly) < 3:
        return Q(0)
    return abs(sum(a * d - b * c for (a, b), (c, d) in zip(poly, poly[1:] + poly[:1]))) / 2


def area_triangle_fan(poly: list[tuple[Q, Q]]) -> Q:
    if len(poly) < 3:
        return Q(0)
    x0, y0 = poly[0]
    acc = Q(0)
    for (x1, y1), (x2, y2) in zip(poly[1:-1], poly[2:]):
        acc += (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0)
    return abs(acc) / 2


def clip_halfplane(poly: list[tuple[Q, Q]], p: tuple[Q, Q], d: Q) -> list[tuple[Q, Q]]:
    if not poly:
        return []
    out: list[tuple[Q, Q]] = []
    for a, b in zip(poly, poly[1:] + poly[:1]):
        va = p[0] * a[0] + p[1] * a[1] - d
        vb = p[0] * b[0] + p[1] * b[1] - d
        if va >= 0:
            out.append(a)
        if va * vb < 0:
            r = va / (va - vb)
            out.append((a[0] + r * (b[0] - a[0]), a[1] + r * (b[1] - a[1])))
    return out


def unique_ccw_convex_polygon(pts: list[tuple[Q, Q]]) -> list[tuple[Q, Q]]:
    uniq = list(dict.fromkeys(pts))
    if len(uniq) < 3:
        return []
    cx = sum(x for x, _ in uniq) / len(uniq)
    cy = sum(y for _, y in uniq) / len(uniq)
    from math import atan2
    return sorted(uniq, key=lambda pt: atan2(float(pt[1] - cy), float(pt[0] - cx)))


def clip_halfplane_vertex_solver(poly: list[tuple[Q, Q]], p: tuple[Q, Q], d: Q) -> list[tuple[Q, Q]]:
    """Independent convex-polygon half-plane clip solving edge-line intersections directly."""
    if len(poly) < 3:
        return []
    cand: list[tuple[Q, Q]] = []
    for x, y in poly:
        if p[0] * x + p[1] * y >= d:
            cand.append((x, y))
    for (x1, y1), (x2, y2) in zip(poly, poly[1:] + poly[:1]):
        va = p[0] * x1 + p[1] * y1 - d
        vb = p[0] * x2 + p[1] * y2 - d
        if (va < 0 and vb > 0) or (va > 0 and vb < 0):
            dx, dy = x2 - x1, y2 - y1
            denom = p[0] * dx + p[1] * dy
            t = -va / denom
            cand.append((x1 + t * dx, y1 + t * dy))
    return unique_ccw_convex_polygon(cand)


def verify_direct_hinges(rc6: Path) -> dict[str, object]:
    dh_path = rc6 / "numerical/stage8_bundle/stage6/input/direct-hinges.json"
    h = json.loads(dh_path.read_text(encoding="utf-8"))
    cut = Q(h["cut"])
    pentagon: list[tuple[Q, Q]] = [(cut, Q(0)), (Q(1), Q(0)), (Q(1), Q(1)), (Q(0), Q(1)), (Q(0), cut)]
    domain_area = 1 - cut * cut / 2
    if area_shoelace(pentagon) != domain_area or area_triangle_fan(pentagon) != domain_area:
        raise AssertionError("Domain pentagon area mismatch")

    hinges = [(tuple(map(Q, p)), Q(d), Q(w)) for p, d, w, *_ in h["hinges"]]
    pieces1 = [clip_halfplane(pentagon, p, d) for p, d, _ in hinges]
    act1 = [area_shoelace(poly) for poly in pieces1]
    exact1 = Q(0)
    for i, (pi, _, wi) in enumerate(hinges):
        for j, (pj, _, wj) in enumerate(hinges):
            exact1 += wi * wj * (pi[0] * pj[0] + pi[1] * pj[1]) * (
                area_shoelace(clip_halfplane(pieces1[i], pj, hinges[j][1])) - act1[i] * act1[j] / domain_area
            )

    pieces2 = [clip_halfplane_vertex_solver(pentagon, p, d) for p, d, _ in hinges]
    act2 = [area_triangle_fan(poly) for poly in pieces2]
    exact2 = Q(0)
    for i, (pi, _, wi) in enumerate(hinges):
        for j, (pj, _, wj) in enumerate(hinges):
            exact2 += wi * wj * (pi[0] * pj[0] + pi[1] * pj[1]) * (
                area_triangle_fan(clip_halfplane_vertex_solver(pieces2[i], pj, hinges[j][1])) - act2[i] * act2[j] / domain_area
            )

    if exact1 != exact2:
        raise AssertionError("Two independent rational norm methods disagreed on direct-hinges.json")

    stored = Q(h["norm_upper"])
    half_shift = (exact1 - stored) / 2
    conservative_shift = Q(451606, 10**18)
    if not (0 < half_shift < conservative_shift):
        raise AssertionError(f"Unexpected hinge shift: {half_shift}")

    return {
        "hinge_count": len(hinges),
        "cut": str(cut),
        "domain_area": str(domain_area),
        "stored_norm_upper": str(stored),
        "stored_norm_upper_decimal": f"{float(stored):.16g}",
        "exact_centered_norm_sq": str(exact1),
        "exact_centered_norm_sq_decimal": f"{float(exact1):.16g}",
        "half_overstatement": str(half_shift),
        "half_overstatement_decimal": f"{float(half_shift):.16g}",
        "conservative_score_shift": str(conservative_shift),
        "two_method_agreement": True,
    }


def verify_stage8_repaired_margins(rc6: Path, half_shift: Q, conservative_shift: Q) -> dict[str, object]:
    final_path = rc6 / "numerical/stage8_bundle/stage8/results/final.json"
    data = json.loads(final_path.read_text(encoding="utf-8"))
    rows_out = []
    core_win_margin = None
    poisson_win_margin = None
    for row in data["trial_signs"]:
        old_m = Q(row["margin_lower"])
        rep_exact = old_m - half_shift
        rep_cons = old_m - conservative_shift
        # Every previously negative row must remain strictly negative; sign stability is checked.
        if old_m <= 0 and not (rep_exact < 0 and rep_cons < 0):
            raise AssertionError(f"Negative row sign failure: {row['cut']} {row['branch']}")
        if row["cut"] == "59239703/100000000" and row["branch"] == "core":
            core_win_margin = (old_m, rep_exact, rep_cons)
            if not (rep_cons > Q(256004, 10**17)):
                raise AssertionError(f"Repaired core margin below Pro floor: {float(rep_cons)}")
        if row["cut"] == "29619683/50000000" and row["branch"] == "poisson":
            poisson_win_margin = (old_m, rep_exact, rep_cons)
            if not (rep_cons > Q(518762, 10**17)):
                raise AssertionError(f"Repaired poisson margin below Pro floor: {float(rep_cons)}")
        rows_out.append({
            "group": row["group"],
            "cut": row["cut"],
            "branch": row["branch"],
            "old_margin_gt_0": old_m > 0,
            "repaired_margin_exact_gt_0": rep_exact > 0,
            "repaired_margin_conservative_gt_0": rep_cons > 0,
        })
    if core_win_margin is None or poisson_win_margin is None:
        raise AssertionError("Missing winning Stage 8 core/poisson rows")
    return {
        "rows_checked": len(rows_out),
        "core_winning_cut": "59239703/100000000",
        "core_old_margin_decimal": f"{float(core_win_margin[0]):.16g}",
        "core_repaired_exact_margin": str(core_win_margin[1]),
        "core_repaired_exact_margin_decimal": f"{float(core_win_margin[1]):.16g}",
        "core_repaired_conservative_margin_decimal": f"{float(core_win_margin[2]):.16g}",
        "poisson_winning_cut": "29619683/50000000",
        "poisson_old_margin_decimal": f"{float(poisson_win_margin[0]):.16g}",
        "poisson_repaired_exact_margin": str(poisson_win_margin[1]),
        "poisson_repaired_exact_margin_decimal": f"{float(poisson_win_margin[1]):.16g}",
        "poisson_repaired_conservative_margin_decimal": f"{float(poisson_win_margin[2]):.16g}",
        "all_negative_controls_remain_negative": True,
    }


def verify_stage8_open_cut_negative_control(rc6: Path) -> dict[str, object]:
    s8 = rc6 / "numerical/stage8_bundle/stage8"
    s7 = rc6 / "numerical/stage8_bundle/stage7"
    r4c = rc6 / "numerical/peeling_clean/r4/code"
    for p in (r4c, s7, s8):
        if str(p) not in sys.path:
            sys.path.insert(0, str(p))
    import restrict_pair as rp  # pure-stdlib helper at top level

    args = types.SimpleNamespace(
        dual=rc6 / "numerical/stage8_bundle/stage6/input/direct-polar.json",
        stream=s7 / "results/stream-open.json",
        candidate=s8 / "results/mixed-refit-fast.json",
    )
    cut, pts, faces, grads, flux = rp.field(args)
    tot_area = Q(0)
    dot_neg_one = Q(0)
    for face, tri_grads in zip(faces, grads, strict=True):
        (x0, y0), (x1, y1), (x2, y2) = (pts[i] for i in face)
        ar = abs((x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)) / 2
        tot_area += ar
        dot_neg_one += ar * (-sum(gx + gy for gx, gy in tri_grads) / Q(3))

    expected = Q("433209708038074293530733450451/3000000000000000000000000000000000000")
    if dot_neg_one != expected or dot_neg_one != -flux or dot_neg_one <= 0:
        raise AssertionError(f"Open-cut (-1,-1) pairing mismatch: {dot_neg_one} vs {expected}")
    if tot_area != 1 - cut * cut / 2:
        raise AssertionError(f"Open-cut total area mismatch: {tot_area}")
    return {
        "cut": str(cut),
        "faces": len(faces),
        "area": str(tot_area),
        "pairing_with_neg_1_neg_1": str(dot_neg_one),
        "pairing_decimal": f"{float(dot_neg_one):.16g}",
        "falsifies_free_polar_membership": True,
    }


def sqrt_up(q: Q) -> Q:
    assert q >= 0
    if q == 0:
        return Q(0)
    scale = 10**80
    scaled = (q.numerator * scale + q.denominator - 1) // q.denominator
    root = isqrt(scaled)
    if root * root < scaled:
        root += 1
    return Q(root, 10**40)


def verify_pro_cubic_ne_disk_crosscheck(rc6: Path) -> dict[str, object]:
    primal_path = rc6 / "numerical/historical_recovery/r4/certificates/primal.json"
    primal = json.loads(primal_path.read_text(encoding="utf-8"))["primal"]
    n = int(primal["n"])
    pts = primal["points"]
    faces = primal["faces"]

    # Strictly inside open NE quarter-disk B_{1/2}(1, 1): (x-1)^2 + (y-1)^2 < 1/4.
    disk_faces = 0
    debit_cubic = Q(0)
    for tri in faces:
        c = [(pts[idx][0], pts[idx][1]) for idx in tri]
        if all(4 * ((x - n) ** 2 + (y - n) ** 2) < n * n for x, y in c):
            disk_faces += 1
            (x0, y0), (x1, y1), (x2, y2) = c
            det = (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)
            if det <= 0:
                raise AssertionError("Non-positive primal face orientation")
            area = Q(det, 2 * n * n)
            # sum_i |grad lambda_i|^2 = sum_i |(e_x, e_y)|^2 * n^2 / det^2
            grad_sq_sum = Q(0)
            for k in range(3):
                xa, ya = c[(k + 1) % 3]
                xb, yb = c[(k + 2) % 3]
                gx = Q((ya - yb) * n, det)
                gy = Q((xb - xa) * n, det)
                grad_sq_sum += gx * gx + gy * gy
            debit_cubic += 9 * area / (80 * grad_sq_sum)

    expected_debit = Q(144333, 10737418240000)
    if disk_faces != 160370 or debit_cubic != expected_debit:
        raise AssertionError(f"NE cubic mismatch: count={disk_faces}, debit={debit_cubic}")

    indep_path = rc6 / "numerical/wave26_repairs/ancestry_receipts/independent_start.json"
    if not indep_path.exists():
        indep_path = rc6 / "numerical/historical_recovery/receipts/independent_start.json"
    indep = json.loads(indep_path.read_text(encoding="utf-8"))
    M = Q(indep["M_pre_quartic"])
    R_core = Q(indep["R_pre_quartic"])
    N = Q(indep["N_pre_quartic"])
    R_cubic = R_core - debit_cubic

    r4c = rc6 / "numerical/historical_recovery/r4/code"
    if str(r4c) not in sys.path:
        sys.path.insert(0, str(r4c))
    import secant_check as sc
    spec = tuple(map(Q, json.loads((rc6 / "numerical/peeling_clean/secant_tensor_bootstrap_57071_strict.json").read_text(encoding="utf-8"))[2]["spec"]))
    s_test = Q(57630, 100000)
    H_upper = sc.null_diff(spec, s_test)[1]
    if not (M > H_upper and R_cubic > 0 and (M - H_upper) ** 2 > R_cubic * N):
        raise AssertionError("Pro cubic NE-disk cross-check failed positivity")
    directed_margin = M - H_upper - sqrt_up(R_cubic * N)
    if not (directed_margin > Q(2474, 10**10)):
        raise AssertionError(f"Unexpected cubic margin: {float(directed_margin)}")
    return {
        "disk_triangle_count": disk_faces,
        "debit_cubic_exact": str(debit_cubic),
        "debit_cubic_decimal": f"{float(debit_cubic):.16g}",
        "S_lower": str(s_test),
        "directed_margin_decimal": f"{float(directed_margin):.16g}",
        "dependency": "Section 4.5 interior Laplacian Delta U = 3 on B_{1/2}(1,1) only (zero boundary test trace)",
    }


def kappa(s: Q) -> Q:
    return 1 / (2 * s) - Q(3, 4) * s


def outward_8(lo: Q, hi: Q) -> tuple[str, str]:
    d = 10**8
    lo_d = (lo.numerator * d) // lo.denominator
    hi_d = (hi.numerator * d + hi.denominator - 1) // hi.denominator
    return f"{lo_d / d:.8f}", f"{hi_d / d:.8f}"


def verify_endpoints() -> dict[str, object]:
    brackets = {}
    specs = {
        "core_ch23_unconditional": (Q(57622, 100000), Q(59239703, 100000000), "0.39973076", "0.43555914"),
        "sec45_enhanced_peeling": (Q(11527107, 20000000), Q(29619683, 50000000), "0.39973809", "0.43525385"),
        "pro_interior_cubic_ne_disk": (Q(57630, 100000), Q(29619683, 50000000), "0.39973809", "0.43537868"),
    }
    for name, (s_lo, s_hi, exp_alo, exp_ahi) in specs.items():
        a_lo, a_hi = kappa(s_hi), kappa(s_lo)
        out_lo, out_hi = outward_8(a_lo, a_hi)
        if (out_lo, out_hi) != (exp_alo, exp_ahi):
            raise AssertionError(f"Outward 8-decimal mismatch for {name}: {(out_lo, out_hi)} != {(exp_alo, exp_ahi)}")
        brackets[name] = {
            "S_interval": [str(s_lo), str(s_hi)],
            "a_interval_exact": [str(a_lo), str(a_hi)],
            "a_outward_8dec": [out_lo, out_hi],
            "width_exact": str(a_hi - a_lo),
            "width_decimal": f"{float(a_hi - a_lo):.12g}",
        }
    return brackets


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).resolve().parent / "wave26_certificates_receipt.json",
    )
    args = parser.parse_args()
    rc6 = Path(__file__).resolve().parents[2]
    sys.set_int_max_str_digits(30000)

    hinge_res = verify_direct_hinges(rc6)
    s8_rep = verify_stage8_repaired_margins(
        rc6,
        Q(hinge_res["half_overstatement"]),
        Q(hinge_res["conservative_score_shift"]),
    )
    neg_ctrl = verify_stage8_open_cut_negative_control(rc6)
    pro_cubic = verify_pro_cubic_ne_disk_crosscheck(rc6)
    brackets = verify_endpoints()

    receipt = {
        "schema_version": "f06-wave26-certificates-receipt-v1",
        "status": "PASS",
        "pure_stdlib_runtime": all(sys.modules.get(m) is None for m in ("numpy", "scipy", "matplotlib")),
        "direct_hinges_repair": hinge_res,
        "stage8_repaired_margins": s8_rep,
        "stage8_open_cut_neg_1_neg_1_control": neg_ctrl,
        "pro_interior_cubic_ne_disk": pro_cubic,
        "brackets": brackets,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(receipt, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
