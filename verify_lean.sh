#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p verification
if [[ "${1:-}" == "--source" ]]; then
  # Use downloaded, pinned mathlib artifacts and elaborate every project source
  # afresh. This avoids Lake rehashing the entire dependency tree.
  lake env python3 verification/compile_sources.py 2>&1 | tee verification/lean_build.log
elif [[ "${1:-}" != "--audit-only" ]]; then
  lake build Conjecture20 MultipartiteRigidityLean UnifiedSpectralRigidityLean 2>&1 | tee verification/lean_build.log
fi
lake env lean MultipartiteAudit.lean 2>&1 | tee verification/multipartite_axioms.log
lake env lean UnifiedAudit.lean 2>&1 | tee verification/unified_axioms.log
python3 - <<'PY'
import re
from pathlib import Path
root = Path("verification")
standard = {"propext", "Classical.choice", "Quot.sound"}
for file in ("lean_build.log", "multipartite_axioms.log", "unified_axioms.log"):
    content = (root / file).read_text()
    if re.search(r"\bsorryAx\b|declaration uses .sorry.", content):
        raise SystemExit(f"Unproved declaration in {file}")
for file, src in (("multipartite_axioms.log", "MultipartiteAudit.lean"),
                  ("unified_axioms.log", "UnifiedAudit.lean")):
    audited = 0
    compiled = 0
    for match in re.finditer(r"^'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                             (root / file).read_text(), re.MULTILINE):
        audited += 1
        name, dependencies = match.groups()
        deps = {x.strip() for x in dependencies.split(",")} if dependencies else set()
        allow_native = name.startswith("Conjecture20.") or name == "UnifiedSpectralRigidityLean.tripartite_exact"
        if deps - (standard | ({"Lean.ofReduceBool"} if allow_native else set())):
            raise SystemExit(f"Unexpected dependency in {name}: {deps}")
        compiled += int("Lean.ofReduceBool" in deps)
    expected = Path(src).read_text().count("#print axioms ")
    if audited != expected: raise SystemExit(f"{file}: expected {expected} entries, found {audited}")
    print(f"{file}: {audited} declarations, {compiled} use Lean.ofReduceBool")
PY
if grep -REn '(^|[[:space:]])(sorry|admit)([[:space:]]|$)|^[[:space:]]*axiom[[:space:]]' \
    Conjecture20 MultipartiteRigidityLean UnifiedSpectralRigidityLean --include='*.lean'; then
  echo 'A proof placeholder or explicit axiom declaration was found.' >&2
  exit 1
fi
echo 'Unified project build and axiom audit passed.'
