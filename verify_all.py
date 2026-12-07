#!/usr/bin/env python3
"""Standalone offline verifier for F06 v1.0.0 (--mode source | fast | lean | numerical | all)."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent

HEAVY_NUMERICAL_DIRS = (
    "numerical/round1",
    "numerical/stage8_bundle",
    "numerical/peeling_clean",
    "numerical/historical_recovery",
    "numerical/round4_anchor",
)


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _check_manifest_file(manifest_name: str) -> None:
    mf = ROOT / manifest_name
    if not mf.is_file():
        raise AssertionError(f"Missing {manifest_name}")
    data = json.loads(mf.read_text("utf-8"))
    for rel, exp in data["files"].items():
        p = ROOT / rel
        if not p.is_file():
            raise AssertionError(f"Missing manifest file ({manifest_name}): {rel}")
        got = sha256_file(p)
        if got != exp:
            raise AssertionError(f"SHA256 mismatch ({manifest_name}) for {rel}: {got} != {exp}")
    print(f"[OK] {manifest_name} verified ({len(data['files'])} files)")


def check_manifest() -> None:
    _check_manifest_file("MANIFEST_SHA256.json")


def check_github_manifest() -> None:
    _check_manifest_file("MANIFEST_GITHUB_SHA256.json")


def require_hydrated_numerical(caller_mode: str) -> None:
    missing = [d for d in HEAVY_NUMERICAL_DIRS if not (ROOT / d).is_dir()]
    if missing:
        raise AssertionError(
            f"--mode {caller_mode} requires the complete Zenodo numerical data trees "
            f"(missing: {', '.join(missing)}). Either run `--mode source` / `--mode lean` on this bare "
            f"GitHub checkout, or hydrate `numerical/` and `MANIFEST_SHA256.json` from the Zenodo archive first."
        )


def check_historical_manifest() -> None:
    hr = ROOT / "numerical" / "historical_recovery"
    manifest = hr / "PACKAGE_SHA256.txt"
    assert manifest.is_file(), "Missing numerical/historical_recovery/PACKAGE_SHA256.txt"
    count = 0
    for ln in manifest.read_text("utf-8").splitlines():
        if not ln.strip():
            continue
        exp, rel = ln.split("  ", 1)
        p = hr / rel
        assert p.is_file(), f"Missing historical_recovery file: {rel}"
        got = sha256_file(p)
        assert got == exp, f"historical_recovery SHA-256 mismatch on {rel}: {got} != {exp}"
        count += 1
    assert count == 149, f"Expected 149 historical_recovery manifest entries, got {count}"
    print(f"[OK] numerical/historical_recovery/PACKAGE_SHA256.txt verified ({count}/{count})")


def check_formal_and_receipts() -> None:
    formal = ROOT / "formal"
    vr_v12 = json.loads((formal / "verification_receipt_v12_wave26.json").read_text("utf-8"))
    assert vr_v12["schema_version"] == "f06-wave26-verification-receipt-v12"
    assert vr_v12["module_count"] == 52
    assert vr_v12["v7_modules_preserved"] == 30
    assert vr_v12["total_lines"] == 22783
    assert vr_v12["total_theorem_and_lemma_decls"] == 512
    assert vr_v12["sorry_count"] == 0 and vr_v12["custom_axiom_count"] == 0
    assert vr_v12["all_public_theorems_axiom_audited"] == vr_v12["total_public_theorems_and_lemmas"] == 275
    assert vr_v12["importers_of_ch36"] == [] and vr_v12["importers_of_audits"] == []
    assert vr_v12["ch45_independent_of_ch44_closures"] is True
    assert vr_v12["scientific_acceptance"] == "NOT_GRANTED"

    cone_audit = json.loads((ROOT / "numerical" / "numerical_cone_audit.json").read_text("utf-8"))
    assert cone_audit["round1"]["result"]["all_requested_witnesses_passed"] is True
    assert cone_audit["stage8_bundle"]["stage8_balance_check"]["excludes_fixed_stress_and_primal"] is True
    assert cone_audit["audit_verdict"]["invalid_certificates_count"] == 0

    rep_dir = ROOT / "numerical" / "wave26_repairs"
    r4_rec = json.loads((rep_dir / "round4_anchor_receipt.json").read_text("utf-8"))
    assert r4_rec["status"] == "PASS"
    assert r4_rec["round4_core_S_lower"] == "28497/50000"
    assert r4_rec["legacy_strict_S_upper"] == "1197/2000"

    w26_rec = json.loads((rep_dir / "wave26_certificates_receipt.json").read_text("utf-8"))
    assert w26_rec["status"] == "PASS"
    assert w26_rec["pure_stdlib_runtime"] is True
    assert w26_rec["direct_hinges_repair"]["two_method_agreement"] is True
    assert w26_rec["stage8_repaired_margins"]["all_negative_controls_remain_negative"] is True
    assert w26_rec["stage8_open_cut_neg_1_neg_1_control"]["falsifies_free_polar_membership"] is True

    anc_dir = rep_dir / "ancestry_receipts"
    ind_start = json.loads((anc_dir / "independent_start.json").read_text("utf-8"))
    assert ind_start["L0"] == "57634877/100000000"
    peel_hist = json.loads((anc_dir / "paid_prefix_peeling_exact.json").read_text("utf-8"))
    assert peel_hist[-1]["checked_S"] == "11527107/20000000"

    vr_v7 = json.loads((formal / "verification_receipt.json").read_text("utf-8"))
    for rel, exp_sha in vr_v7["source_sha256_map"].items():
        got = sha256_file(formal / rel)
        assert got == exp_sha, f"v7 module altered: {rel}"

    r = subprocess.run(
        [sys.executable, "-B", "scripts/audit_all_axioms.py", "--skip-axioms"],
        cwd=str(formal),
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert r.returncode == 0, f"audit_all_axioms --skip-axioms failed:\n{r.stdout}\n{r.stderr}"
    print(f"[OK] Formal source & DAG invariants verified: {r.stdout.strip()}")


def check_source_tier() -> None:
    check_github_manifest()
    check_formal_and_receipts()

    for rel in (
        "paper/short_report.pdf",
        "paper/full_monograph.pdf",
        "paper/pro_closures/F06_Upper_Boundary_Closure.pdf",
        "paper/pro_closures/F06_Northeast_Poisson_Disk.pdf",
        "paper/original_manuscript_snapshot/Rochet-Chone-research.pdf",
        "paper/figures/chord_onset.png",
        "paper/figures/geometry_and_welfare.png",
    ):
        p = ROOT / rel
        assert p.is_file() and p.stat().st_size > 10000, f"Missing or tiny asset: {rel}"

    py = sys.executable
    pc_dir = ROOT / "supplements" / "pro_ch6_profit_and_exclusion" / "profit_code"
    r_v = subprocess.run([py, "-B", "verify.py", "a0_n12.json", "a001_n12.json"], cwd=str(pc_dir), capture_output=True, text=True, timeout=60)
    assert r_v.returncode == 0, f"profit_code fast verify failed:\n{r_v.stdout}\n{r_v.stderr}"

    # Negative control: run_historical_recovery.py MUST refuse existing non-empty output directories
    with tempfile.TemporaryDirectory() as td:
        nonempty = pathlib.Path(td) / "user_existing"
        nonempty.mkdir()
        sentinel = nonempty / "DO_NOT_DELETE.txt"
        payload = "preserve_user_data_v1_0_0\n"
        sentinel.write_text(payload, encoding="utf-8")
        r_guard = subprocess.run(
            [py, "-B", str(ROOT / "numerical" / "wave26_repairs" / "run_historical_recovery.py"), "--output", str(nonempty)],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert r_guard.returncode != 0, "run_historical_recovery.py unexpectedly exited 0 on non-empty output directory"
        assert sentinel.is_file() and sentinel.read_text("utf-8") == payload, "run_historical_recovery.py deleted/modified sentinel!"

    print("[OK] Bare GitHub source tier checks (manifest, PDFs, formal invariants, profit_code, output-dir guard) verified")


def run_wave26_stdlib_verifier(out_json: pathlib.Path) -> None:
    script = ROOT / "numerical" / "wave26_repairs" / "verify_wave26_certificates.py"
    r = subprocess.run(
        [sys.executable, "-S", "-B", str(script), "--out", str(out_json)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert r.returncode == 0, f"verify_wave26_certificates stdlib check failed:\n{r.stdout}\n{r.stderr}"
    rec = json.loads(out_json.read_text("utf-8"))
    assert rec["pure_stdlib_runtime"] is True and rec["status"] == "PASS"


def check_fast_hydrated() -> None:
    require_hydrated_numerical("fast")
    check_manifest()
    check_source_tier()
    check_historical_manifest()

    py = sys.executable
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = pathlib.Path(tmpdir)
        cmds = [
            (ROOT / "numerical" / "round1", [py, "-B", "code/selfcheck.py"]),
            (ROOT / "numerical" / "stage8_bundle" / "stage6", [py, "-B", "test_stage6.py"]),
            (
                ROOT / "numerical" / "stage8_bundle" / "stage8",
                [py, "-B", "replay8.py", "--stage6", "../stage6", "--stage7", "../stage7", "--work", str(tmp), "--receipts-only"],
            ),
        ]
        for cwd, cmd in cmds:
            r = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, timeout=60)
            assert r.returncode == 0, f"Fast numerical check failed: {cmd}\n{r.stdout}\n{r.stderr}"

        # Pure-stdlib Stage 8 hinge repair, (-1,-1) control, & Pro NE-disk verification via python -S
        run_wave26_stdlib_verifier(tmp / "wave26_fast_check.json")

        # Negative control: PREFIX_RUNS=0 must fail cleanly
        peel_tmp = tmp / "peeling_neg"
        shutil.copytree(ROOT / "numerical" / "peeling_clean", peel_tmp)
        env_neg = os.environ.copy()
        env_neg["PREFIX_RUNS"] = "0"
        r_neg = subprocess.run(
            [py, "-B", "paid_prefix_peeling_exact.py", "--out", str(tmp / "neg_out.json")],
            cwd=str(peel_tmp / "stage6_review"),
            env=env_neg,
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert r_neg.returncode != 0, "PREFIX_RUNS=0 negative control unexpectedly exited 0"
    print("[OK] Full hydrated fast checks (MANIFEST_SHA256, 149/149 historical, Stage 8 stdlib, PREFIX_RUNS=0 guard) verified")


def check_lean_full() -> None:
    formal = ROOT / "formal"
    lake_bin = shutil.which("lake")
    if not lake_bin:
        exe = "lake.exe" if os.name == "nt" else "lake"
        cand = pathlib.Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / exe
        if cand.is_file():
            lake_bin = str(cand)
    assert lake_bin, "lake executable not found on PATH or ~/.elan"

    r_build = subprocess.run([lake_bin, "build"], cwd=str(formal), check=False)
    assert r_build.returncode == 0, f"lake build failed with code {r_build.returncode}"
    with tempfile.TemporaryDirectory() as tmpdir:
        out_receipt = pathlib.Path(tmpdir) / "verification_receipt_v12_check.json"
        r_ax = subprocess.run(
            [sys.executable, "-B", "scripts/audit_all_axioms.py", "--lake", lake_bin, "--out", str(out_receipt)],
            cwd=str(formal),
            check=False,
        )
        assert r_ax.returncode == 0, f"audit_all_axioms.py failed with code {r_ax.returncode}"
        rec = json.loads(out_receipt.read_text("utf-8"))
        assert rec["module_count"] == 52
        assert rec["all_public_theorems_axiom_audited"] == rec["total_public_theorems_and_lemmas"] == 275
        assert rec["sorry_count"] == 0 and rec["custom_axiom_count"] == 0
    print("[OK] Full standalone Lean/Lake build and all-theorem axiom audit passed")


def check_numerical_full(include_heavy: bool, with_full_ancestry: bool, with_round4_anchor: bool) -> None:
    require_hydrated_numerical("numerical")
    py = sys.executable
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = pathlib.Path(tmpdir)
        peel_tmp = tmp / "peeling_clean"
        shutil.copytree(ROOT / "numerical" / "peeling_clean", peel_tmp)
        peel_out = tmp / "paid_prefix_peeling_exact_replay.json"
        r_peel = subprocess.run(
            [py, "-B", "paid_prefix_peeling_exact.py", "--out", str(peel_out)],
            cwd=str(peel_tmp / "stage6_review"),
            check=False,
        )
        assert r_peel.returncode == 0, "paid_prefix_peeling_exact.py failed"
        orig_peel = peel_tmp / "stage6_review" / "paid_prefix_peeling_exact.json"
        assert sha256_file(peel_out) == sha256_file(orig_peel), "paid_prefix_peeling_exact output SHA mismatch vs original"

        run_wave26_stdlib_verifier(tmp / "wave26_certificates_check.json")

        pc_dir = ROOT / "supplements" / "pro_ch6_profit_and_exclusion" / "profit_code"
        r_v = subprocess.run([py, "-B", "verify.py", "a0_n12.json", "a001_n12.json", "a05_n12.json", "a2_n12.json"], cwd=str(pc_dir), check=False)
        assert r_v.returncode == 0, "profit_code verify.py failed"
        for fn in ("a0_n12.json", "a05_n12.json", "a2_n12.json"):
            r_p = subprocess.run([py, "-B", "premium.py", fn], cwd=str(pc_dir), check=False)
            assert r_p.returncode == 0, f"profit_code premium.py failed on {fn}"

        if with_full_ancestry:
            anc_out = tmp / "ancestry_replay"
            r_hr = subprocess.run(
                [
                    py, "-B",
                    str(ROOT / "numerical" / "wave26_repairs" / "run_historical_recovery.py"),
                    "--peeling", "--full-ancestry", "--output", str(anc_out),
                ],
                cwd=str(ROOT),
                check=False,
            )
            assert r_hr.returncode == 0, "run_historical_recovery.py --peeling --full-ancestry failed"

        if with_round4_anchor:
            r_r4 = subprocess.run(
                [
                    py, "-B",
                    str(ROOT / "numerical" / "wave26_repairs" / "verify_round4_anchor.py"),
                    "--out", str(tmp / "round4_anchor_check.json"),
                ],
                cwd=str(ROOT),
                check=False,
            )
            assert r_r4.returncode == 0, "verify_round4_anchor.py failed"

        if include_heavy:
            r1 = subprocess.run(
                [
                    py, "-B",
                    "code/verify.py",
                    "certificates/primal.json",
                    "certificates/dual.json",
                    "--residual",
                    "--slope", "43/80", "1/2", "7/10", "2/25", "3/25",
                    "--upper", "31/50",
                    "--profile-upper",
                    "--point", "57/100", "0", "17/100", "3/200", "3/20",
                    "--point", "7/10", "61/100", "0", "1/50", "1/50",
                    "--result", str(tmp / "round1_result.json"),
                ],
                cwd=str(ROOT / "numerical" / "round1"),
                check=False,
            )
            assert r1.returncode == 0, "Full round1 verify.py failed"
            r8 = subprocess.run(
                [py, "-B", "replay8.py", "--stage6", "../stage6", "--stage7", "../stage7", "--work", str(tmp / "stage8_work")],
                cwd=str(ROOT / "numerical" / "stage8_bundle" / "stage8"),
                check=False,
            )
            assert r8.returncode == 0, "Full stage8 replay8.py failed"
    print("[OK] Standalone numerical replays passed")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["source", "fast", "lean", "numerical", "all"], default="source")
    ap.add_argument("--include-heavy", action="store_true", help="Also run ~9-min Round 1 & Stage 8 full LP replays")
    ap.add_argument("--full-ancestry", "--with-full-ancestry", dest="with_full_ancestry", action="store_true", help="Also replay full-ancestry upstream historical recovery + 19:17 + peeling")
    ap.add_argument("--with-round4-anchor", action="store_true", help="Also replay Round 4 Core anchor (28487/50000 -> 28497/50000)")
    args = ap.parse_args()

    if args.mode == "source":
        check_source_tier()
    if args.mode in ("fast", "all"):
        check_fast_hydrated()
    if args.mode in ("lean", "all"):
        check_lean_full()
    if args.mode in ("numerical", "all"):
        check_numerical_full(args.include_heavy, args.with_full_ancestry, args.with_round4_anchor)
    print(f"ALL v1.0.0 VERIFICATION CHECKS PASSED (mode={args.mode})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
