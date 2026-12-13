#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p verification
lake build +UnifiedSpectralRigidityLean.V05 2>&1 | tee verification/v05_build.log
lake env lean V05Audit.lean 2>&1 | tee verification/v05_axioms.log
python3 - <<'PY'
from pathlib import Path
import re
p = Path('V05Audit.lean')
log = Path('verification/v05_axioms.log').read_text()
expected = p.read_text().count('#print axioms ')
rows = re.findall(r"^'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log, re.M)
assert len(rows) == expected, (len(rows), expected)
for name, deps in rows:
    assert set(x.strip() for x in deps.split(',') if x.strip()) <= {'propext','Classical.choice','Quot.sound'}, (name,deps)
for name in ['v05_build.log','v05_axioms.log']:
    assert not re.search(r'\bsorryAx\b|declaration uses .sorry.', Path('verification',name).read_text())
print('V05 closed-layer audit passed:', len(rows), 'declarations')
PY
if [[ "${1:-}" == "--check-open" ]]; then
  # Compatibility entry point should also elaborate without placeholders.
  lake env lean V05Unfinished.lean 2>&1 | tee verification/v05_open.log
  ! grep -Eq 'sorryAx|declaration uses .sorry.' verification/v05_open.log
fi
