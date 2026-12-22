#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if [[ $# -gt 1 || (${1:-} != "" && $1 != --wfail) ]]; then
  echo "Usage: bash scripts/check.sh [--wfail]" >&2
  exit 2
fi

lake build --wfail
lake env lean -DwarningAsError=true scripts/Consumer.lean

# Compare the entire report, including declaration names and order.
actual=$(lake env lean -DwarningAsError=true scripts/Axioms.lean)
expected=$(awk '/^#print axioms / {
  # The three elementary half-turn facts need no choice.
  choice = ($3 ~ /^(rc_apply|rc_rc|Avoids1324[.]rc_closed)$/ ? "" : " Classical.choice,")
  printf "\047Av1324Involution.%s\047 depends on axioms: [propext,%s Quot.sound]\n", $3, choice
}' scripts/Axioms.lean)
if [[ "$actual" != "$expected" || "$actual" != *"'Av1324Involution.involution_growth_rate'"* ]]; then
  echo "Unexpected axiom report" >&2
  diff -u <(printf '%s\n' "$expected") <(printf '%s\n' "$actual") >&2 || true
  exit 1
fi
printf '%s\n' "$actual"

# Optional independent checks for local development.
if [[ -n ${STATEMENT_LINTER:-} ]]; then
  python3 "$STATEMENT_LINTER" run --project "$PWD" --module Av1324Involution \
    --decl Av1324Involution.involution_growth_rate:0 \
    --decl Av1324Involution.ordinary_growth_rate:0 \
    --decl Av1324Involution.tendsto_involutions:0
fi
