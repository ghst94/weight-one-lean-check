"""Strict checks on the Lean outputs, then write CERTIFICATE.md.

Exits non-zero (and writes no certificate) if any check fails.
"""
import datetime
import hashlib
import json
import os
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LEAN_FILE = "WeightOneCoreSupersymmetry.lean"
EXPECTED_DECLS = [
    "TateWeightOne.realPart_of_two_sided_weight",
    "TateWeightOne.primitive_zero_weight",
    "TateWeightOne.finite_sample_nonnegative",
    "TateWeightOne.relative_error_lower_bound",
    "TateWeightOne.multiplet_count",
    "TateWeightOne.iia_multiplet_count",
    "TateWeightOne.paired_mode_norm_sq",
    "TateWeightOne.harmonic_ward_compression",
    "TateWeightOne.squared_half_weight",
    "TateWeightOne.tensor_weight_add",
    "TateWeightOne.relative_gram_nonnegative",
]
EXPECTED_MAIN = [
    "riemannHypothesis",
    "riemannZeta_eq_zero_re",
    "LFunction_ne_zero_of_half_lt_re",
    "LFunction_eq_zero_re",
    "LFunction_eq_zero_re_of_isPrimitive",
]
GRH_COMMIT = "72fead102f663d5c7a407964a13dc0cf9d977207"

failures = []


def fail(msg):
    failures.append(msg)
    print("FAIL:", msg)


def sha256(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def parse_axioms(text):
    """Map declaration name -> set of axioms from #print axioms output."""
    out = {}
    for name, axs in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        out[name] = {a.strip() for a in axs.split(",") if a.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        out[name] = set()
    return out


# 1. Source checks: no new axioms, no sorry/admit, no kernel-bypass options.
src = open(LEAN_FILE, encoding="utf-8").read()
code = re.sub(r"/-.*?-/", "", src, flags=re.S)          # block comments
code = re.sub(r"--[^\n]*", "", code)                     # line comments
for pat, what in [
    (r"^\s*(private\s+|protected\s+)?axiom\b", "axiom declaration"),
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bimplemented_by\b|@\[extern", "implemented_by/extern"),
    (r"debug\.skipKernelTC", "skipKernelTC"),
    (r"^\s*unsafe\b", "unsafe"),
]:
    if re.search(pat, code, flags=re.M):
        fail(f"source contains {what}")

# 2. Build log.
build = open("build.log", encoding="utf-8", errors="replace").read()
m = re.search(r"Build completed successfully \((\d+) jobs\)", build)
if not m:
    fail("lake build did not complete successfully")
jobs = m.group(1) if m else "?"
if re.search(r"^error", build, flags=re.M):
    fail("error lines in build.log")

# 3. Main theorems.
main_log = open("print_axioms.log", encoding="utf-8").read()
main_ax = parse_axioms(main_log)
for d in EXPECTED_MAIN:
    if d not in main_ax:
        fail(f"no axiom report for main theorem {d}")
    elif not main_ax[d] <= ALLOWED:
        fail(f"{d} uses non-standard axioms {sorted(main_ax[d] - ALLOWED)}")

# 4. Companion file.
w1 = open("weight_one.log", encoding="utf-8").read()
if "exit=0" not in w1:
    fail("WeightOneCoreSupersymmetry.lean did not compile (non-zero exit)")
if re.search(r"\berror[:(]", w1):
    fail("errors reported while compiling WeightOneCoreSupersymmetry.lean")
w1_ax = parse_axioms(w1)
for d in EXPECTED_DECLS:
    if d not in w1_ax:
        fail(f"no axiom report for {d}")
    elif not w1_ax[d] <= ALLOWED:
        fail(f"{d} uses non-standard axioms {sorted(w1_ax[d] - ALLOWED)}")

if failures:
    print(f"\n{len(failures)} check(s) failed; no certificate written.")
    sys.exit(1)

# 5. Write certificate.
lean_version = open("lean_version.txt").read().strip()
manifest = json.load(open("grh-lean/grh-compact/lake-manifest.json"))
mathlib_rev = next(
    (p.get("rev") for p in manifest.get("packages", []) if p.get("name") == "mathlib"),
    "unknown",
)


def fmt(ax):
    return "none" if not ax else ", ".join(sorted(ax))


now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
lines = [
    f"# Verification certificate `{os.environ.get('TAG', '')}`",
    "",
    "All checks passed. This certificate covers **only** the Lean declarations listed below.",
    "",
    "## Subject",
    "",
    f"- File: `{LEAN_FILE}`",
    f"- SHA-256: `{sha256(LEAN_FILE)}`",
    f"- Repository commit: `{os.environ.get('GITHUB_SHA', 'unknown')}`",
    f"- Run: {os.environ.get('RUN_URL', 'unknown')}",
    f"- Date: {now}",
    "",
    "## Environment",
    "",
    f"- Imported project: `lsernau/grh-lean` at `{GRH_COMMIT}`, directory `grh-compact`",
    f"- Toolchain: {lean_version}",
    f"- Mathlib revision: `{mathlib_rev}` (prebuilt official Mathlib cache)",
    f"- `grh-compact` rebuilt from source with no project cache: {jobs} jobs, no errors",
    "",
    "## Checks",
    "",
    "- Source declares no `axiom`, and uses no `sorry`, `admit`, `native_decide`,",
    "  `implemented_by`/`extern`, `unsafe` or `debug.skipKernelTC`.",
    "- Every declaration below depends only on Lean's standard axioms",
    "  (`propext`, `Classical.choice`, `Quot.sound`) or on none.",
    "",
    "## Imported main theorems (`scripts/PrintAxioms.lean`)",
    "",
    "| Declaration | Axioms |",
    "|---|---|",
]
lines += [f"| `{d}` | {fmt(main_ax[d])} |" for d in EXPECTED_MAIN]
lines += [
    "",
    "## Companion declarations",
    "",
    "| Declaration | Axioms |",
    "|---|---|",
]
lines += [f"| `{d}` | {fmt(w1_ax[d])} |" for d in EXPECTED_DECLS]
lines += [
    "",
    "## Log hashes (SHA-256)",
    "",
]
lines += [f"- `{p}`: `{sha256(p)}`" for p in ("build.log", "print_axioms.log", "weight_one.log")]
lines += [
    "",
    "## Scope",
    "",
    "This certifies that the eleven companion declarations are proved in Lean 4 from the",
    "imported `grh-lean` theorems and Lean's standard axioms. It does **not** certify the",
    "explicit formula, the Hilbert completion, Theorem 9.1 of the manuscript as a whole, or",
    "any physical statement; those are not formalized. Mathlib declarations are taken from",
    "the official Mathlib build cache and were not re-checked in this run.",
    "",
]
open("CERTIFICATE.md", "w").write("\n".join(lines))
print(open("CERTIFICATE.md").read())
