#!/usr/bin/env bash
# Recalculate the public controls offline. Lean is optional.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
if [[ $# -gt 1 ]]; then echo "Choose one verification mode." >&2; exit 2; fi
mode="${1:---audit}"
case "$mode" in
  --audit|--all)
    for study in clock-free-exchange energy-distribution; do
      bash "$study/verify.sh"
    done
    for study in optical forward composition thermal reciprocity planck; do
      python3 -B "../$study/verify.py"
    done
    python3 -B study_counts.py
    ;;
  --lean) ;;
  *) echo "Use bash verify.sh [--audit|--lean|--all]" >&2; exit 2 ;;
esac
if [[ "$mode" == --lean || "$mode" == --all ]]; then
  python3 -B verify-lean.py
fi
