#!/usr/bin/env python3
"""Audit the Vizing73 Lean 4 source and replay closed proof terms in independent kernels."""

from __future__ import annotations

import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
PACKAGE = "Vizing73"
AUDIT = PACKAGE + ".Audit"
VERSION = "4.35.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"(?:\b(?:sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by|extern)\b|set_option\s+linter\.)"
)
PRINT = re.compile(r"^#print axioms ([.\w]+)$", re.MULTILINE)
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
EMPTY = re.compile(r"'([^']+)' does not depend on any axioms")
KERNEL_REPORTS = {
    "leanchecker": ROOT / "leanchecker_report.txt",
    "leanchecker-paranoid": ROOT / "leanchecker_paranoid_report.txt",
}
TOOLS = ("lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin")

# SHA-256 of each whitespace-normalized *native* specification, independent
# of the internal definitions and the terms purporting to prove them.
GATES = {
    "vizing_domination_above_73_100": "120c7f88c83adb6938351067632ea71838d90971651148d8f3724893c0e8aa97",
    "vizing_domination_floor_succ": "43c6ee72d04fcb8b9cbe585de498e21fa45e1279d403be173dce308d26090a0e",
    "tutte_berge_formula": "0cf71014084cf9d9bfea3e9654c2a9077fa47e2dcc8caea9f55b3804b7847ec9",
    "common_center_matching": "522b557241a8649b70eaa10278f76fb9e560dc80c70d1b810ae3f9fde943b830",
    "bidirectional_coupling": "8c8dd872586efdff1f485a6799a117e86bf2066b96cd5e6a3a266920a3f8613c",
}
MAIN_TARGETS = [
    "Vizing73.vizing_domination_above_73_100",
    "Vizing73.vizing_domination_floor_succ",
    "Vizing73.Audit.spec_gate_vizing_domination_above_73_100",
    "Vizing73.Audit.spec_gate_vizing_domination_floor_succ",
    "Vizing73.common_centers",
    "Vizing73.clean_incidence",
    "Vizing73.partition_range",
    "Vizing73.reservation",
    "Vizing73.square_range",
    "Vizing73.Parts.absence",
    "Vizing73.Parts.replacement",
    "Vizing73.weighted_partition_inequality",
    "Vizing73.improved_packing",
    "Vizing73.transferred_upper",
    "Vizing73.tutte_berge_formula",
    "Vizing73.Audit.spec_gate_tutte_berge_formula",
    "Vizing73.Matching.tutte_barrier",
    "Vizing73.common_center_component_reduction",
    "Vizing73.LocalData.component",
    "Vizing73.recover_weights",
    "Vizing73.local_sampling_lower_bound",
    "Vizing73.sampling_principle",
    "Vizing73.bidirectional_coupling",
    "Vizing73.Cert.gcdFuel_pos",
    "Vizing73.Cert.gcdFuel_dvd",
    "Vizing73.Cert.reducePoint_exact",
    "Vizing73.Cert.quadOK_sound",
    "Vizing73.Cert.balance_sound",
    "Vizing73.Cert.edge_sound",
    "Vizing73.Cert.all_loads",
    "Vizing73.Cert.certificate_ok",
    "Vizing73.Cert.certificate_coverage_valid",
    "Vizing73.exclude_box",
    "Vizing73.floor_succ_iff",
    "Vizing73.common_center_matching",
    "Vizing73.Audit.spec_gate_common_center_matching",
    "Vizing73.Audit.spec_gate_bidirectional_coupling",
    "Vizing73.separated_floor",
    "Vizing73.sampling_components",
    "Vizing73.Cert.replay_sound",
    "Vizing73.Cert.polygon_principle",
    "Vizing73.Cert.interior_test",
    "Vizing73.Cert.expanded_sound",
    "Vizing73.domination_of_principles",
    "Vizing73.structural_results",
    "Vizing73.Audit.verified_bundle",
]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def checked(cmd, env, *, stdin=None):
    proc = subprocess.run(
        cmd,
        cwd=ROOT,
        env=env,
        input=stdin,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    require(proc.returncode == 0, f"{cmd[0]} exited {proc.returncode}:\n{proc.stdout[-7000:]}")
    return proc.stdout


def source_audit():
    files = sorted(
        p
        for p in ROOT.rglob("*.lean")
        if not {".lake", ".git", "_refs"}.intersection(p.relative_to(ROOT).parts)
    )
    require(files, "No .lean files found")
    counts, digests, findings = {}, {}, []
    for path in files:
        lines = path.read_text(encoding="utf-8").splitlines()
        name = str(path.relative_to(ROOT))
        counts[name] = len(lines)
        digests[name] = sha256(path)
        for number, line in enumerate(lines, 1):
            code_part = line.split("--", 1)[0]
            if FORBIDDEN.search(code_part) or re.search(r"\bpush_neg\b|∑\s+\w+\s+in\b",code_part):
                findings.append(f"{name}:{number}: {line.strip()}")
    require(not findings, "\n".join(findings))
    require(
        (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + VERSION,
        "Unexpected Lean toolchain pin",
    )
    audit_text = (ROOT / PACKAGE / "Audit.lean").read_text(encoding="utf-8")
    explicit = PRINT.findall(audit_text)
    require(Counter(explicit) == Counter(MAIN_TARGETS),
            f"Audit targets differ: {set(explicit) ^ set(MAIN_TARGETS)}")
    rev = "56a005855ea17e0b0958f73ec801ae140b0a1679"
    config = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    require(f'rev = "{rev}"' in config and f'name = "{PACKAGE}"' in config, "Package or revision mismatch")
    manifest = ROOT / "lake-manifest.json"
    require(sha256(manifest) == "2d3ee2fccfad378b3904e24a8e0a9fd10880c779da47ced7d5a50b379aacaf31", "Reference manifest differs")
    package = ROOT / PACKAGE
    for path in files:
        body = path.read_text(encoding="utf-8")
        require(body.startswith("module\n\npublic import ") and "@[expose] public section" in body,
                f"Wrong module header in {path}")
    modules = {str(p.relative_to(ROOT).with_suffix("")).replace(os.sep, "."): p for p in files}
    visited = set()
    def visit(name, ancestors):
        require(name in modules, f"Unresolved import {name}")
        require(name not in ancestors, f"Cycle of imports through {name}")
        if name in visited:
            return
        body = modules[name].read_text(encoding="utf-8")
        for mod in re.findall(r"^public import (\S+)$", body, re.MULTILINE):
            if mod != "Mathlib" and not mod.startswith("Mathlib."):
                visit(mod, ancestors | {name})
        visited.add(name)
    visit(PACKAGE, set())
    require(visited == set(modules), f"Unreachable source modules: {set(modules)-visited}")
    specs = (package / "SpecGates.lean").read_text(encoding="utf-8")
    main = (package / "Main.lean").read_text(encoding="utf-8")
    raw_gates = re.findall(
        r"^theorem spec_gate_(\w+) :\s*SpecGate\.\1 =\s*(\(.*?\)) := rfl$",
        audit_text, re.M | re.S)
    require(len(raw_gates) == len(GATES) and {n for n, _ in raw_gates} == set(GATES),
            "Gate identities differ from the expected specification list")
    for name, rhs in raw_gates:
        digest = hashlib.sha256(" ".join(rhs.split()).encode()).hexdigest()
        require(digest == GATES[name], "Changed native specification of " + name)
    for name in ("common_center_component_reduction", "weighted_partition_inequality",
                 "local_sampling_lower_bound", "certificate_coverage_valid"):
        require(f"def {name} : Prop :=" in specs and f"SpecGate.{name}" in main,
                f"Missing structural specification {name}")
    for t in GATES:
        name = t.split(".")[-1]
        require(f"def {name} : Prop :=" in specs, f"Missing specification of {name}")
        require(f"theorem {name} : SpecGate.{name} :=" in main, f"Missing headline {name}")
        require(f"theorem spec_gate_{name} :" in audit_text, f"Missing specification gate for {name}")
    require(audit_text.count(") := rfl") == len(GATES), "Wrong number of definitional gates")
    for segment in audit_text.split("theorem spec_gate_")[1:]:
        body = segment.split(") := rfl", 1)[0]
        require(body.count("SpecGate.") == 1 and "Vizing73." not in body,
                "Native gate refers to a custom definition on the right")
    require(config.startswith('name = "vizing_73"') and
            all(re.search(r"^" + key + r"\s*=\s*false$",config,re.M) for key in
                ("autoImplicit","relaxedAutoImplicit")), "Implicit variables or package mismatch")
    require(re.findall(r"^public import (\S+)$",modules[PACKAGE].read_text(),re.M)==[AUDIT],
            "Root should only import the audit")
    require(all(re.match(r"module\n\n(?:public import [\w.]+\n)+\n@\[expose\] public section(?:\n|$)",
                         p.read_text()) for p in files),"Header order or visibility mismatch")
    for segment in audit_text.split("theorem spec_gate_")[1:]:
        raw=segment.split(") := rfl",1)[0].split("=\n",1)[1]
        needed = {
            "tutte_berge_formula": ("oddComponents", "deleteVerts", "IsMatching", "Fintype.card"),
            "common_center_matching": ("sInf", "IsMatching", "SimpleGraph ↥Z", "Adj :=", "Z.card"),
            "bidirectional_coupling": ("16/100", "d₁+d₂", "ℚ"),
        }.get(segment.split()[0], ("sInf", "Finset", "Set.univ", "SimpleGraph (V × W)", "Adj :="))
        require(all(x in raw for x in needed),
                "Missing native definition")
        forbidden_aliases = set()
        for module in modules.values():
            forbidden_aliases.update(re.findall(
                r"^(?:noncomputable )?(?:structure|inductive|def|abbrev) ([\w.]+)",module.read_text(),re.M))
        require(not any(re.search(r"(?<![\w.])"+re.escape(n)+r"(?![\w.])",raw) for n in forbidden_aliases),
                "A project symbol occurs in the expanded statement")
    sys.dont_write_bytecode = True
    from generate_certificate import run as check_data
    check_data()
    print(f"Checked {len(GATES)} pinned native specification sources and {len(visited)} reachable modules.")
    return {
        "static_targets": len(explicit),
        "native_statement_sha256": GATES,
        "mathlib_revision": rev,
        "file_count": len(files),
        "total_lines": sum(counts.values()),
        "per_file_lines": counts,
        "source_sha256": digests,
        "forbidden_constructs": 0,
    }


def check_axioms(lake, env):
    lean = [lake, "env", "lean", "--stdin"]
    audit_text = (ROOT / PACKAGE / "Audit.lean").read_text(encoding="utf-8")
    explicit = sorted(set(PRINT.findall(audit_text)))
    for req in MAIN_TARGETS:
        require(req in explicit, f"Missing #print axioms for {req} in Audit.lean")
    query = f"import {PACKAGE}\n" + "".join(f"#print axioms {t}\n" for t in explicit)
    output = checked(lean, env, stdin=query)
    found = {n: [] for n in EMPTY.findall(output)}
    for n, raw in AXIOMS.findall(output):
        found[n] = sorted(v.strip() for v in raw.split(",") if v.strip())
    require(set(explicit) == set(found), f"Axiom output mismatch: missing={set(explicit)-set(found)}")
    for name, values in found.items():
        require(set(values) <= ALLOWED, f"Unpermitted axioms for {name}: {values}")
    return explicit, found, output


def inspect_export(path: Path, targets: set[str]):
    names, found, assumptions = {0: ""}, set(), set()
    counts = Counter()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        require(meta["lean"]["version"] == VERSION, "Wrong compiler version in proof export")
        lines = 1
        for raw in stream:
            lines += 1
            digest.update(raw)
            row = json.loads(raw)
            if "in" in row:
                part = row.get("str") or row["num"]
                atom = part["str"] if "str" in part else str(part["i"])
                parent = names[part["pre"]]
                names[row["in"]] = f"{parent}.{atom}" if parent else atom
            elif "inductive" in row:
                for key in ("types", "ctors", "recs"):
                    counts[key] += len(row["inductive"][key])
            elif "il" not in row and "ie" not in row:
                kind, decl = next(iter(row.items()))
                require(kind in ("def", "thm", "axiom", "opaque", "quot"), f"Unknown declaration category {kind}")
                counts[kind] += 1
                name = names[decl["name"]]
                if kind == "axiom":
                    require(name in ALLOWED, "Unpermitted export assumption " + name)
                    assumptions.add(name)
                if name in targets:
                    require(
                        kind == "thm" and "type" in decl and "value" in decl,
                        f"{name} is missing an exported theorem type or proof",
                    )
                    found.add(name)
    require(found == targets, f"Missing exported proofs: {sorted(targets - found)}")
    return {
        "lean_version": VERSION,
        "lean_githash": meta["lean"]["githash"],
        "exporter": meta["exporter"],
        "format": meta["format"],
        "bytes": path.stat().st_size,
        "lines": lines,
        "sha256": digest.hexdigest(),
        "axioms": sorted(assumptions),
        "targets": sorted(found),
        "decl_counts": dict(counts),
        "total_exported_decls": sum(counts.values()),
    }


def elapsed(t):
    return round(time.monotonic() - t, 2)


def replay(label, cmd, env):
    print(f"Replaying {label} ...", flush=True)
    started = time.monotonic()
    output = checked(cmd, env)
    print(f"  PASS ({elapsed(started):.2f}s)", flush=True)
    return {"exit_code": 0, "seconds": elapsed(started), "output": output.strip()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static-only", action="store_true", help="Run only static source hygiene checks.")
    parser.add_argument("--fresh", action="store_true", help="Also recheck Audit from scratch with leanchecker --fresh.")
    parser.add_argument("--threads", type=int, default=4, help="Rust nanoda_bin checker threads.")
    parser.add_argument("--json-out", type=Path, default=ROOT / "lean_audit_report.json")
    parser.add_argument("--nanoda-out", type=Path, default=ROOT / "nanoda_report.txt")
    parser.add_argument("--axioms-out", type=Path, default=ROOT / "axioms_report.txt")
    parser.add_argument("--archive", type=Path, help="Optionally retain the replayed NDJSON as gzip.")
    args = parser.parse_args()
    require(args.threads > 0, "Thread count must be positive")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    started = time.monotonic()

    report = source_audit()
    print(f"Source audit passed for {report['file_count']} files, {report['total_lines']} lines.", flush=True)
    if args.static_only:
        print(f"Forbidden constructs: {report['forbidden_constructs']}. Lean v{VERSION}, "
              f"Mathlib {report['mathlib_revision'][:8]}, manifest and {report['static_targets']} print targets checked.")
        print("Source checks only. Elaboration, warnings, proof dependencies and kernel replay are untested.")
        return

    env = dict(os.environ)
    elan = Path(env.get("ELAN_HOME") or Path.home() / ".elan")
    env["PATH"] = str(elan / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = str(args.threads)
    lake = shutil.which("lake", path=env["PATH"])
    require(lake, "Lake was not found")
    bins = {}
    for name in TOOLS:
        resolved = checked([lake, "env", "sh", "-c", 'command -v "$1"', "sh", name], env).strip()
        require(resolved and Path(resolved).is_file(), "Missing binary " + name)
        bins[name] = resolved

    t = time.monotonic()
    checked([lake, "--wfail", "build", PACKAGE], env)
    report["build"] = {"exit_code": 0, "warnings": 0, "seconds": elapsed(t)}
    targets, axioms, axioms_text = check_axioms(lake, env)
    args.axioms_out.write_text(axioms_text, encoding="utf-8")
    report.update(axioms=axioms, explicit_audit_targets=targets)
    print(f"Build and theorem axiom checks passed for {len(targets)} audit targets.", flush=True)

    with tempfile.TemporaryDirectory(prefix="vizing73-audit-") as tmp:
        export = Path(tmp) / "certificates.ndjson"
        t = time.monotonic()
        with export.open("wb") as out:
            subprocess.run(
                [lake, "env", bins["leanexport"], AUDIT, "--", *targets],
                cwd=ROOT,
                env=env,
                stdout=out,
                check=True,
            )
        report["export"] = inspect_export(export, set(targets))
        report["export"]["seconds"] = elapsed(t)
        print(
            f"Checked proof export {report['export']['sha256']} ({report['export']['total_exported_decls']} decls).",
            flush=True,
        )
        for binary in ("leanchecker", "leanchecker-paranoid"):
            report[binary + "_from_export"] = replay(
                binary + " --from-export",
                [bins[binary], "--from-export", str(export)],
                env,
            )
            replay_data = report[binary + "_from_export"]
            KERNEL_REPORTS[binary].write_text(
                f"{PACKAGE} {binary} --from-export\n"
                f"Lean v{VERSION}\nExport SHA-256: {report['export']['sha256']}\n"
                f"Exit code: {replay_data['exit_code']}\nSeconds: {replay_data['seconds']}\n"
                f"{replay_data['output']}\n", encoding="utf-8")
        if args.fresh:
            report["leanchecker_fresh"] = replay(
                "lake env leanchecker --fresh " + AUDIT,
                [lake, "env", "leanchecker", "--fresh", AUDIT],
                env,
            )
        config = Path(tmp) / "nanoda.json"
        config.write_text(
            json.dumps(
                {
                    "export_file_path": str(export),
                    "permitted_axioms": sorted(ALLOWED),
                    "unpermitted_axiom_hard_error": True,
                    "nat_extension": True,
                    "string_extension": True,
                    "pp_to_stdout": True,
                    "print_success_message": True,
                    "num_threads": args.threads,
                }
            )
        )
        nanoda = replay("Rust nanoda_bin", [bins["nanoda_bin"], str(config)], env)
        match = re.search(r"^Checked (\d+) declarations with no errors\s*$", nanoda["output"], re.MULTILINE)
        require(match, "Rust checker did not report its successful declaration count")
        count = int(match[1])
        require(
            count == report["export"]["total_exported_decls"],
            f"Rust declaration count {count} disagrees with NDJSON inventory {report['export']['total_exported_decls']}",
        )
        nanoda.update(declarations=count, errors=0, threads=args.threads)
        report["nanoda_bin"] = nanoda
        args.nanoda_out.write_text(
            f"{PACKAGE} Quadruple-Kernel & nanoda_bin Verification Report\n"
            f"=============================================================\n"
            f"Lean version: {VERSION}\n"
            f"Export SHA-256: {report['export']['sha256']}\n"
            f"Exported targets: {', '.join(targets)}\n"
            f"Exported axioms: {', '.join(report['export']['axioms'])}\n"
            f"Total exported declarations: {count}\n"
            f"leanchecker --from-export: PASS ({report['leanchecker_from_export']['seconds']}s)\n"
            f"leanchecker-paranoid --from-export: PASS ({report['leanchecker-paranoid_from_export']['seconds']}s)\n"
            f"nanoda_bin: PASS ({nanoda['seconds']}s) — {nanoda['output']}\n",
            encoding="utf-8",
        )
        if args.archive:
            args.archive.parent.mkdir(parents=True, exist_ok=True)
            with export.open("rb") as src, args.archive.open("wb") as dest:
                with gzip.GzipFile(filename="", mode="wb", fileobj=dest, mtime=0) as compressed:
                    shutil.copyfileobj(src, compressed)
            report["archive_sha256"] = sha256(args.archive)

    report["elapsed_seconds"] = elapsed(started)
    args.json_out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"All requested checks passed. Rust checked {count} declarations with zero errors.", flush=True)


if __name__ == "__main__":
    main()
