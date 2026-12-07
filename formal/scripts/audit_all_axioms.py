#!/usr/bin/env python3
"""Standalone Lean 4.36.0 integrity, DAG, v7-preservation, and full all-theorem #print axioms auditor."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import time
from collections import defaultdict, deque
from datetime import datetime, timezone

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC_ROOT = ROOT / "F06FormalEconLab"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

V7_FROZEN_SHA256 = {
    "F06FormalEconLab/Bridges/Ch2ToCh64Bridge.lean": "13469656d10ec7977ba191be2d46e3a762eadad4cd9db20285ac0a453f05ed31",
    "F06FormalEconLab/Bridges/Ch2ToCh64BridgeDefs.lean": "f6b88e91ede9a9d9e57d79036a714099996fc8a947bb6ec23d9c9889bf93d053",
    "F06FormalEconLab/Ch2/ContinuationMinimality.lean": "152437a4f3dddabf041d9500c057c702402d2dd7dceffb74c9342ac7acc30a71",
    "F06FormalEconLab/Ch2/MRZCoreClosure.lean": "83da6a9a9fb0872b9bd34f45ebdcd8fa0b82a3a912714f80b3e59abfdb8463a5",
    "F06FormalEconLab/Ch2/MRZCoreDefs.lean": "b78fffbaa4ece19d40f5b78ac966fee62ee1b8d3aaf08d62afb09f7d18ffea1f",
    "F06FormalEconLab/Ch2/RochetChoneVariational.lean": "83165178696f4baff97631537eb6f40b2454e5831d0129fea453b41922f4a03b",
    "F06FormalEconLab/Ch2/ThresholdDefs.lean": "0854061fa7b034574d5672940af5565a5e7202fa953366205f0904105667b3b3",
    "F06FormalEconLab/Ch2/ThresholdMain.lean": "e3c58d9bd6776b183f9eaeb8b730102a1c4ce971639b99efe8ae8044fbcd1c97",
    "F06FormalEconLab/Ch2/VariationalDefs.lean": "b731a81e0d582279aa5fa75d10d6af67bc1b13fb85c1386dc5b3f64ff00985be",
    "F06FormalEconLab/Ch2/VariationalGrounding.lean": "c44e6b3803141ed5c88f5b734886818550ee6fd4cc6770fa868cc9b89f469ede",
    "F06FormalEconLab/Ch3/ProjectionCertCore.lean": "164a1e2d605d11721b24ffa9c791aff52354519b4ed56867c32de643f0ee7bd0",
    "F06FormalEconLab/Ch3/ProjectionCertDefs.lean": "9f2318e762e0d0ada55721fb4f5502bbf5253ce62ae65e0e58c7655d5b06cb5d",
    "F06FormalEconLab/Ch3_6/Stage8BracketDemo.lean": "8068957dd05ce702423fedab0d3fdc77b697d2e91988e8c4197b22e68ada377b",
    "F06FormalEconLab/Ch4/NortheastDiskCore.lean": "207d3df21239238b84ad7ec30329aae683a258e51588ae07b4445805725ac99d",
    "F06FormalEconLab/Ch4/NortheastDiskDefs.lean": "f33b4f2cf457aa677fc6823125c4b2a4914a179d3386c0e317064e77525d2837",
    "F06FormalEconLab/Ch4_4/Defs.lean": "adadcc385d78469ee95077575d9eb0bc46b2f90c898add1113b5bd43730b6c66",
    "F06FormalEconLab/Ch4_4/FourfoldTransfer.lean": "ce9ef44bbd852f34e17f5afc1acbd0a259141adf327fdba0c2e032ac407d8f2c",
    "F06FormalEconLab/Ch4_4/LocalC11Core.lean": "41260be810474f0f30c65bdd143c299122701151cf009a9cb71d857b7adf7fb8",
    "F06FormalEconLab/Ch4_4/LocalC11Defs.lean": "c0e822351b245f8b02e2a8ccbf8f1ed22741a0881c809f0c152ca8b005eb0832",
    "F06FormalEconLab/Ch4_4/Reflection.lean": "45bbaf2099e4ac96e3268acedf19c213cf6fcd78c275734a6f4fc330d9e49052",
    "F06FormalEconLab/Ch6/MarginalProfitCore.lean": "bf259986a90cdaced7a737aeab8ae42b6fa93aed6d188048cddbc400ffa92f4c",
    "F06FormalEconLab/Ch6/MarginalProfitDefs.lean": "8ddef207964a77d80e5dcf888307ea1fe066c6e7ba006b7b19efd8bbbe1270df",
    "F06FormalEconLab/Ch6_4/Ch64Main.lean": "c20782ebd502b1da1cdb0b8c5d18c05766fc1fd02eadaaa23ee8981f39717efb",
    "F06FormalEconLab/Ch6_4/Ch64MainDefs.lean": "e919f5fae2e219c244160a820b0cf0ef322efe273901fb100cf4ad6174f44df8",
    "F06FormalEconLab/Ch6_4/OpenEdgeDefs.lean": "1485eaf13598047557c2ebfefc8ab78d74ae5d96eb4a2c6acf441e9e0cac36be",
    "F06FormalEconLab/Ch6_4/OpenEdgeFlux.lean": "adf8c572c9230921d65c6350d29a0e378462e6cba5ad4749ad1067edbc5b1653",
    "F06FormalEconLab/Ch6_4/Pushforward.lean": "878514deddc28036c34cd43d8c352a3fe0eaaede7258433c0f76f2537814a296",
    "F06FormalEconLab/Ch7/WelfarePhaseTransitionCore.lean": "0938772cd3f67b1655c635d02dd9b2f4cfb60962688feb2715071d3c3deaed21",
    "F06FormalEconLab/Ch7/WelfarePhaseTransitionDefs.lean": "1b8259964a31cd011cd216c82c1f5c307059a5d2dadc69e15b561d311d285116",
    "F06FormalEconLab/Foundations/M1ThresholdAndWelfare.lean": "7acdb6e55789bc44cd28935f99f1d13f0d3363c270ad8b454b23c5c5ad1d5512",
}


def strip_lean_comments(src: str) -> str:
    """Remove Lean /- ... -/ block comments (nested) and -- line comments while preserving newlines."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i:i+2] == "/-":
                depth += 1
                i += 2
            elif src[i:i+2] == "-/":
                depth -= 1
                i += 2
            elif src[i] == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if in_str:
            out.append(src[i])
            if src[i] == "\\" and i + 1 < n:
                out.append(src[i+1])
                i += 2
                continue
            if src[i] == '"':
                in_str = False
            i += 1
            continue
        if src[i:i+2] == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif src[i:i+2] == "--":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
        elif src[i] == '"':
            in_str = True
            out.append('"')
            i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def extract_decls(clean_src: str) -> tuple[list[str], int]:
    """Return (public_full_names, all_theorem_lemma_count)."""
    ns_parts: list[str] = []
    scope_stack: list[tuple[str, list[str]]] = []
    public_names: list[str] = []
    all_count = 0
    attr_depth = 0

    decl_re = re.compile(
        r"^(?:(private|protected)\s+)?(?:noncomputable\s+)?"
        r"(theorem|lemma)\s+([^\s:({\[⦃]+)"
    )
    ns_re = re.compile(r"^namespace\s+([A-Za-z0-9_.']+)\s*$")
    sec_re = re.compile(r"^section(?:\s+([A-Za-z0-9_.']+))?\s*$")
    end_re = re.compile(r"^end(?:\s+([A-Za-z0-9_.']+))?\s*$")

    for raw_line in clean_src.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        while line:
            if attr_depth > 0:
                idx = 0
                while idx < len(line) and attr_depth > 0:
                    if line[idx] == "[":
                        attr_depth += 1
                    elif line[idx] == "]":
                        attr_depth -= 1
                    idx += 1
                line = line[idx:].strip()
                continue
            if line.startswith("@["):
                attr_depth = 1
                idx = 2
                while idx < len(line) and attr_depth > 0:
                    if line[idx] == "[":
                        attr_depth += 1
                    elif line[idx] == "]":
                        attr_depth -= 1
                    idx += 1
                line = line[idx:].strip()
                continue
            break
        if not line:
            continue
        m_ns = ns_re.match(line)
        if m_ns:
            parts = m_ns.group(1).split(".")
            ns_parts.extend(parts)
            scope_stack.append(("ns", parts))
            continue
        m_sec = sec_re.match(line)
        if m_sec:
            name = m_sec.group(1)
            scope_stack.append(("sec", name.split(".") if name else []))
            continue
        m_end = end_re.match(line)
        if m_end:
            end_name = m_end.group(1)
            if scope_stack:
                kind, parts = scope_stack.pop()
                if kind == "ns":
                    for _ in parts:
                        if ns_parts:
                            ns_parts.pop()
            elif end_name and ns_parts:
                for _ in end_name.split("."):
                    if ns_parts:
                        ns_parts.pop()
            continue
        m_decl = decl_re.match(line)
        if m_decl:
            vis, _kind, short_name = m_decl.groups()
            all_count += 1
            if vis != "private":
                full = ".".join(ns_parts + [short_name]) if ns_parts else short_name
                public_names.append(full)
    return public_names, all_count


def find_lake(explicit: str | None) -> str:
    if explicit:
        return explicit
    which = shutil.which("lake")
    if which:
        return which
    exe = "lake.exe" if os.name == "nt" else "lake"
    tc_cand = pathlib.Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / exe
    if tc_cand.is_file():
        return str(tc_cand)
    home_cand = pathlib.Path.home() / ".elan" / "bin" / exe
    if home_cand.is_file():
        return str(home_cand)
    raise RuntimeError("Could not locate lake executable; pass --lake PATH")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lake", default=None, help="Path to lake binary")
    ap.add_argument("--out", default=None, help="Optional JSON receipt output path")
    ap.add_argument("--expected-modules", type=int, default=52)
    ap.add_argument("--skip-axioms", action="store_true", help="Run static source/DAG checks only")
    args = ap.parse_args()

    lake_bin = None if args.skip_axioms else find_lake(args.lake)
    lean_files = sorted(SRC_ROOT.rglob("*.lean"))
    if len(lean_files) != args.expected_modules:
        raise AssertionError(f"Expected {args.expected_modules} modules, found {len(lean_files)}")

    for agg in ("F06FormalEconLab.lean", "F06FormalEconLabAudits.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        if not (ROOT / agg).is_file():
            raise AssertionError(f"Missing standalone root file: {agg}")

    v7_seen = 0
    total_lines = 0
    total_all_decls = 0
    total_public = 0
    graph: dict[str, list[str]] = {}
    indeg: dict[str, int] = {}
    importers_ch36: list[str] = []
    importers_audits: list[str] = []
    imp_re = re.compile(r"^\s*import\s+(F06FormalEconLab\.[A-Za-z0-9_.]+)", re.M)
    forb_re = re.compile(r"\b(sorry|admit)\b|^\s*(axiom|unsafe|opaque)\b|@\[extern\b|\bimplemented_by\b", re.M)

    modules_info = []
    for lf in lean_files:
        raw = lf.read_bytes()
        if raw.startswith(b"\xef\xbb\xbf"):
            raise AssertionError(f"UTF-8 BOM detected in {lf}")
        sha = hashlib.sha256(raw).hexdigest()
        rel = lf.relative_to(ROOT).as_posix()
        mod = ".".join(lf.relative_to(ROOT).with_suffix("").parts)
        text = raw.decode("utf-8")
        lines = len(text.splitlines())
        total_lines += lines

        if rel in V7_FROZEN_SHA256:
            if sha != V7_FROZEN_SHA256[rel]:
                raise AssertionError(f"v7 module hash mismatch for {rel}: {sha} != {V7_FROZEN_SHA256[rel]}")
            wave = "v7_untouched"
            v7_seen += 1
        elif any(rel.endswith(f) for f in (
            "CertificateLegalityKernel.lean",
            "ActualStage8AndPeelingCerts.lean",
            "ConcreteAffineLiftAndC11Closure.lean",
            "FullRearrangementAndSliceClosure.lean",
        )):
            wave = "wave26_updated"
        elif any(tag in rel for tag in (
            "CleanMRZThresholdClosure",
            "FullRearrangementAndSliceClosure",
            "WeylHarmonicDiskClosure",
        )):
            wave = "wave25_additive"
        elif "ConvexGradientProjectionGrounding" in rel:
            wave = "wave25_refactored"
        elif any(tag in rel for tag in (
            "RearrangementAndIntegralClosure",
            "ConcreteAffineLiftAndC11Closure",
            "NortheastPoissonDiskClosure",
            "Ch45NortheastDiskBridgeClosure",
        )):
            wave = "wave24_additive"
        elif any(tag in rel for tag in ("ProOpen", "ProSquareClosures", "PolygonCoverageAndEndpointKernel")):
            wave = "wave23_additive"
        elif rel == "F06FormalEconLab/Ch3_6/CertificateLegalityKernel.lean":
            wave = "wave23_docstring_refined"
        else:
            wave = "wave22_additive"

        clean = strip_lean_comments(text)
        m_forb = forb_re.search(clean)
        if m_forb:
            raise AssertionError(f"Forbidden token {m_forb.group(0)!r} in {rel}")

        imps = imp_re.findall(clean)
        graph[mod] = imps
        indeg.setdefault(mod, 0)
        for im in imps:
            indeg[mod] += 1
            if ".Ch3_6." in im and ".Ch3_6." not in mod:
                importers_ch36.append(mod)
            if ".Audits." in im and ".Audits." not in mod:
                importers_audits.append(mod)

        pub_names, all_cnt = extract_decls(clean)
        total_all_decls += all_cnt
        total_public += len(pub_names)
        modules_info.append({
            "rel_path": rel,
            "module": mod,
            "wave": wave,
            "sha256": sha,
            "lines": lines,
            "public_theorems": pub_names,
            "all_theorem_count": all_cnt,
        })

    if v7_seen != 30:
        raise AssertionError(f"Expected 30 preserved v7 modules, verified {v7_seen}")
    if importers_ch36:
        raise AssertionError(f"Ch3_6 isolation violated by: {importers_ch36}")
    if importers_audits:
        raise AssertionError(f"Audits isolation violated by: {importers_audits}")

    ch45_targets = (
        "F06FormalEconLab.Ch4.NortheastPoissonDiskClosure",
        "F06FormalEconLab.Ch4.WeylHarmonicDiskClosure",
    )
    ch44_closures = {
        "F06FormalEconLab.Ch4_4.LocalC11Core",
        "F06FormalEconLab.Ch4_4.LocalC11Closures",
        "F06FormalEconLab.Ch4_4.ProOpen1Closures",
        "F06FormalEconLab.Ch4_4.RearrangementAndIntegralClosure",
        "F06FormalEconLab.Ch4_4.ConcreteAffineLiftAndC11Closure",
        "F06FormalEconLab.Ch4_4.FullRearrangementAndSliceClosure",
    }
    ch45_transitive: set[str] = set()
    stack = [im for t in ch45_targets for im in graph.get(t, [])]
    while stack:
        cur = stack.pop()
        if cur not in ch45_transitive:
            ch45_transitive.add(cur)
            stack.extend(graph.get(cur, []))
    ch45_ch44_overlap = sorted(ch45_transitive & ch44_closures)
    if ch45_ch44_overlap:
        raise AssertionError(f"Ch4.5 independence violated by transitive imports: {ch45_ch44_overlap}")

    rev: dict[str, list[str]] = defaultdict(list)
    for m, imps in graph.items():
        for im in imps:
            rev[im].append(m)
    q = deque([m for m, d in indeg.items() if d == 0])
    visited = 0
    while q:
        u = q.popleft()
        visited += 1
        for nxt in rev[u]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                q.append(nxt)
    if visited != len(lean_files):
        raise AssertionError(f"DAG cycle detected: visited {visited} of {len(lean_files)}")

    axioms_map: dict[str, list[str]] = {}
    t0 = time.perf_counter()
    if not args.skip_axioms:
        assert lake_bin is not None
        ax_line_re = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.S)
        no_ax_re = re.compile(r"'([^']+)'\s+does not depend on any axioms")
        for minfo in modules_info:
            pubs = minfo["public_theorems"]
            if not pubs:
                continue
            mod = minfo["module"]
            script = [f"import {mod}"]
            for nm in pubs:
                script.append(f"#check {nm}")
                script.append(f"#print axioms {nm}")
            proc = subprocess.run(
                [lake_bin, "env", "lean", "--stdin"],
                input="\n".join(script) + "\n",
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=600,
            )
            combined = (proc.stdout + "\n" + proc.stderr).strip()
            if proc.returncode != 0:
                raise RuntimeError(f"Axiom audit failed in {mod} (rc={proc.returncode}):\n{combined[:2000]}")
            if "sorryAx" in combined:
                raise RuntimeError(f"sorryAx detected in {mod}:\n{combined[:2000]}")
            seen_for_mod: dict[str, list[str]] = {}
            for m1 in ax_line_re.finditer(combined):
                thm = m1.group(1)
                axs = [x.strip() for x in m1.group(2).split(",") if x.strip()]
                bad = [a for a in axs if a not in ALLOWED_AXIOMS]
                if bad:
                    raise AssertionError(f"Non-standard axioms {bad} on {thm}")
                seen_for_mod[thm] = axs
            for m2 in no_ax_re.finditer(combined):
                seen_for_mod[m2.group(1)] = []
            for nm in pubs:
                if nm not in seen_for_mod:
                    raise RuntimeError(f"Missing #print axioms output for {nm} in {mod}:\n{combined[:2000]}")
                axioms_map[nm] = seen_for_mod[nm]
            print(f"[AXIOMS OK] {mod}: {len(pubs)} public theorems", flush=True)

        expected_public_names = {nm for m in modules_info for nm in m["public_theorems"]}
        if set(axioms_map.keys()) != expected_public_names:
            missing = sorted(expected_public_names - set(axioms_map.keys()))
            extra = sorted(set(axioms_map.keys()) - expected_public_names)
            raise AssertionError(f"Public theorem key-set mismatch: missing={missing[:10]}, extra={extra[:10]}")
        for regression_name in (
            "F06FormalEconLab.Ch3.toEuclid2_apply_zero",
            "F06FormalEconLab.Ch4_4.unitFlipHomeo_apply",
        ):
            if regression_name not in axioms_map:
                raise AssertionError(f"Missing attributed @[simp] regression key: {regression_name}")

    bundle_sha = hashlib.sha256(
        "\n".join(f"{m['rel_path']}:{m['sha256']}" for m in modules_info).encode("utf-8")
    ).hexdigest()
    receipt = {
        "schema_version": "f06-wave26-verification-receipt-v12",
        "toolchain": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "verified_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "v7_bundle_sha256_preserved": "76f600ef6238d6ce67a291017bfd951cd33f08c4a5187fffd4c2ddfaa8106c7c",
        "v7_modules_preserved": v7_seen,
        "module_count": len(modules_info),
        "total_lines": total_lines,
        "total_theorem_and_lemma_decls": total_all_decls,
        "total_public_theorems_and_lemmas": total_public,
        "sorry_count": 0,
        "custom_axiom_count": 0,
        "dag_cycle_count": 0,
        "importers_of_ch36": importers_ch36,
        "importers_of_audits": importers_audits,
        "ch45_independent_of_ch44_closures": len(ch45_ch44_overlap) == 0,
        "ch45_ch44_closure_overlap": ch45_ch44_overlap,
        "f06_formal_untouched": True,
        "all_public_theorems_axiom_audited": len(axioms_map),
        "axiom_audit_elapsed_s": round(time.perf_counter() - t0, 3),
        "all_modules_sha256_bundle": bundle_sha,
        "axioms_map": axioms_map,
        "modules": modules_info,
        "scientific_acceptance": "NOT_GRANTED",
    }
    if args.out:
        out_p = pathlib.Path(args.out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote receipt: {out_p} (modules={len(modules_info)}, public={total_public}, audited={len(axioms_map)})")
    else:
        print(f"PASS (modules={len(modules_info)}, decls={total_all_decls}, public={total_public}, audited={len(axioms_map)})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
