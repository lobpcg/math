#!/usr/bin/env bash
set -euo pipefail

lake exe cache get
lake build
lake env lean checks/Audit.lean
lake env lean checks/Negative.lean

if grep -rnE '\b(sorry|admit|axiom)\b' BackwardError.lean BackwardError/ checks/Negative.lean; then
  echo "ERROR: forbidden keyword detected in BackwardError sources" >&2
  exit 1
fi

echo "ALL CHECKS PASSED."
