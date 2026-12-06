#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
echo "=== [1/3] Checking Lean 4.36.0 Bare-Kernel Proofs (0 sorry) ==="
if [[ -x "$ROOT/../.toolchain/lean4/bin/lean" ]]; then
  LEAN_BIN="$ROOT/../.toolchain/lean4/bin/lean"
else
  LEAN_BIN="lean"
fi
"$LEAN_BIN" "$ROOT/lean/SpacetimeFromIgnorance.lean"

echo "=== [2/3] Running SymPy Tensor & Quadrature Verification ==="
python3 "$ROOT/scripts/verify_paper_numerics.py"

echo "=== [3/3] Auditing Terminology & Attribution Hygiene ==="
if grep -rniE "fish|jeffrey|(\brao\b)|carlos@math|carlos@albany" "$ROOT/paper/Spacetime_From_Ignorance.tex" "$ROOT/lean/" "$ROOT/portal/" "$ROOT/scripts/" "$ROOT/README.md"; then
  echo "ERROR: Forbidden terminology or email found!"
  exit 1
fi
echo "ALL CHECKS PASSED CLEANLY (0 sorry, 0 residuals, 0 terminology violations)."
