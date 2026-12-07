#!/usr/bin/env python3
"""Self-contained exact replay of the inherited Round 4 Core anchor (28487/50000 -> 28497/50000)."""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def check_round4_manifest(anchor_dir: Path, r4_dir: Path) -> dict[str, str]:
    sums_path = anchor_dir / "ROUND4_FULL_SHA256SUMS.txt"
    expected: dict[str, str] = {}
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        digest, rel = line.split("  ", 1)
        expected[rel] = digest

    verified: dict[str, str] = {}
    needed_anchor = [
        "certificates/replay-plan.json",
        "results/strip.json",
        "results/secant-directed.json",
    ]
    needed_r4 = [
        "certificates/primal.json",
        "certificates/polar-base.json",
        "certificates/nearhalf-open.json",
        "results/gram.json",
        "results/secant-adapted.json",
    ]
    for base, rels in ((anchor_dir, needed_anchor), (r4_dir, needed_r4)):
        for rel in rels:
            with (base / rel).open("rb") as f:
                got = hashlib.file_digest(f, "sha256").hexdigest()
            if got != expected[rel]:
                raise AssertionError(f"Round 4 SHA-256 mismatch for {rel}: {got} != {expected[rel]}")
            verified[rel] = got
    return verified


def run_step(code_dir: Path, cwd: Path, script: str, *args: object) -> None:
    cmd = [sys.executable, "-B", "-X", "utf8", "-u", str(code_dir / script), *map(str, args)]
    subprocess.run(cmd, cwd=str(cwd), check=True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).resolve().parent / "round4_anchor_receipt.json",
        help="Output JSON receipt path",
    )
    args = parser.parse_args()

    rc6_root = Path(__file__).resolve().parents[2]
    r4_dir = rc6_root / "numerical/historical_recovery/r4"
    anchor_dir = rc6_root / "numerical/round4_anchor"
    verified_inputs = check_round4_manifest(anchor_dir, r4_dir)

    with tempfile.TemporaryDirectory(prefix="f06-r4-anchor-") as td:
        work = Path(td) / "r4"
        shutil.copytree(r4_dir, work)
        for rel in (
            "certificates/replay-plan.json",
            "results/strip.json",
            "results/secant-directed.json",
        ):
            dst = work / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(anchor_dir / rel, dst)

        code = work / "code"
        data = work / "certificates"
        results = work / "results"
        primal = data / "primal.json"
        polar = data / "polar-base.json"

        run_step(code, work, "test_round4.py")
        legacy_out = work / "legacy.json"
        run_step(code, work, "legacy_replay.py", "--output", legacy_out)
        legacy = json.loads(legacy_out.read_text(encoding="utf-8"))
        legacy_lo, legacy_hi = map(Q, legacy["strict_S_interval"])
        if legacy_lo != Q(28487, 50000):
            raise AssertionError(f"Unexpected legacy lower endpoint: {legacy_lo}")

        gram_out = work / "gram.json"
        run_step(code, work, "common.py", primal, polar, gram_out)
        if json.loads(gram_out.read_text(encoding="utf-8")) != json.loads((results / "gram.json").read_text(encoding="utf-8")):
            raise AssertionError("Round 4 Gram mismatch")

        local_out = work / "local.json"
        strip_out = work / "strip.json"
        run_step(code, work, "directed.py", primal, polar, gram_out, strip_out, "--local-data", local_out, "--verify", results / "strip.json")

        lo = legacy_lo
        for label, extra in (("secant-directed", []), ("secant-adapted", ["--adapted"])):
            sec_out = work / f"{label}.json"
            run_step(
                code,
                work,
                "secant_directed.py",
                primal,
                polar,
                gram_out,
                local_out,
                sec_out,
                "--verify",
                results / f"{label}.json",
                "--known",
                str(lo),
                *extra,
            )
            rows = json.loads(sec_out.read_text(encoding="utf-8"))
            lo = max(lo, *(Q(row["new_lower"]) for row in rows if row["new_lower"]))

        if lo != Q(28497, 50000):
            raise AssertionError(f"Expected Round 4 core lower 28497/50000, got {lo}")

        receipt = {
            "schema_version": "f06-wave26-round4-anchor-receipt-v1",
            "status": "PASS",
            "legacy_strict_S_lower": str(legacy_lo),
            "legacy_strict_S_upper": str(legacy_hi),
            "round4_core_S_lower": str(lo),
            "round4_core_S_lower_decimal": f"{float(lo):.12g}",
            "verified_inputs_sha256": verified_inputs,
        }
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        print(json.dumps(receipt, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
