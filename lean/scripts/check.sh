#!/usr/bin/env bash
# Run from any directory. With no argument, retain the full CI check.
set -euo pipefail
cd "$(dirname "$0")/.."

usage() {
  echo 'Usage: scripts/check.sh [main|consequences|all]' >&2
  exit 2
}

(( $# <= 1 )) || usage
case "${1-all}" in
  main)
    modules=(ReflectedFiber.Main ReflectedFiber.Test.Main)
    scripts/lake build "${modules[@]}"
    ;;
  consequences)
    modules=(ReflectedFiber.Consequences ReflectedFiber.Test.Consequences)
    scripts/lake build "${modules[@]}"
    ;;
  all)
    scripts/lake build ReflectedFiber
    sources=$(find ReflectedFiber -name '*.lean' | sort)
    modules=()
    while IFS= read -r file; do
      file=${file%.lean}
      modules+=("${file//\//.}")
    done <<< "$sources"
    ;;
  *) usage ;;
esac

# collectAxioms follows proof dependencies, including declarations in imported modules.
scripts/lake env lean --run scripts/AxiomAudit.lean "${modules[@]}"
