#!/usr/bin/env python3
"""Cross-platform runner for untouched numerical/historical_recovery/replay.py.

Verifies all 149 entries in historical_recovery/PACKAGE_SHA256.txt before running.
On Windows, stages an exact copy in a temporary directory and places a tiny
LF-newline shim (sitecustomize.py) on PYTHONPATH so JSON receipts written by
historical Path.write_text() calls match the canonical Linux LF bytes checked
by replay.py without modifying any of the 149 archived files.
"""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


SITECUSTOMIZE_CODE = """\
from pathlib import Path as _Path

_orig_write_text = _Path.write_text


def _lf_write_text(self, data, encoding=None, errors=None, newline=None):
    if newline is None:
        newline = "\\n"
    return _orig_write_text(self, data, encoding=encoding, errors=errors, newline=newline)


_Path.write_text = _lf_write_text
"""


def verify_149_manifest(hr_dir: Path) -> int:
    rows = (hr_dir / "PACKAGE_SHA256.txt").read_text(encoding="utf-8").splitlines()
    count = 0
    for ln in rows:
        if not ln.strip():
            continue
        expected, rel = ln.split("  ", 1)
        with (hr_dir / rel).open("rb") as f:
            got = hashlib.file_digest(f, "sha256").hexdigest()
        if got != expected:
            raise AssertionError(f"PACKAGE_SHA256 mismatch: {rel}")
        count += 1
    if count != 149:
        raise AssertionError(f"Expected 149 entries in PACKAGE_SHA256.txt, found {count}")
    return count


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rc5", type=Path, default=None)
    parser.add_argument("--peeling", action="store_true")
    parser.add_argument("--full-ancestry", action="store_true")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()

    rc6 = Path(__file__).resolve().parents[2]
    hr_dir = rc6 / "numerical/historical_recovery"

    out_dir = args.output.resolve()
    if out_dir.exists():
        if not out_dir.is_dir():
            print(f"ERROR: output path exists and is not a directory: {out_dir}", file=sys.stderr)
            return 2
        if any(out_dir.iterdir()):
            print(f"ERROR: refusing to overwrite non-empty output directory: {out_dir}", file=sys.stderr)
            return 2

    count = verify_149_manifest(hr_dir)
    print(f"Verified untouched historical_recovery/PACKAGE_SHA256.txt: {count}/{count}")

    extra_args = []
    if args.rc5 is not None:
        extra_args.extend(["--rc5", str(args.rc5.resolve())])
    if args.peeling:
        extra_args.append("--peeling")
    if args.full_ancestry:
        extra_args.append("--full-ancestry")
    extra_args.extend(["--output", str(out_dir)])

    if os.name != "nt":
        subprocess.run([sys.executable, "-B", str(hr_dir / "replay.py"), *extra_args], cwd=str(hr_dir), check=True)
        return 0

    with tempfile.TemporaryDirectory(prefix="f06-hr-win-") as td:
        stage = Path(td) / "historical_recovery"
        shutil.copytree(hr_dir, stage)
        # replay.py puts stage/stage6_review on PYTHONPATH for every child process.
        (stage / "stage6_review/sitecustomize.py").write_text(SITECUSTOMIZE_CODE, encoding="utf-8", newline="\n")
        subprocess.run([sys.executable, "-B", str(stage / "replay.py"), *extra_args], cwd=str(stage), check=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
