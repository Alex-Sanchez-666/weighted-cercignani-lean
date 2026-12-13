#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 validate.py
lake exe cache get
lake build ReviewUniform
out=$(mktemp -d .lake/audit-XXXXXX)
echo "$out"
lake env lean --root=checks checks/Statements.lean | tee "$out/Statements.log"
test "$(grep -c '^SECTION ' "$out/Statements.log")" = 15
lake env lean --root=checks checks/ReviewAudit.lean | tee "$out/ReviewAudit.log"
grep -F 'PAPER_CHECK modules=731 constants=5237' "$out/ReviewAudit.log"
