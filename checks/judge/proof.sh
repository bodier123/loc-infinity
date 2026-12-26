#!/usr/bin/env bash
# Run in lake env, before the submission is staged. Keep the challenge
# and this audit client outside the Goal import graph.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT

lean -R "$here" -o "$out/Traversal.olean" "$here/Traversal.lean"
case "${1:-}" in
  '') lean -R "$here" -o "$out/Challenge.olean" "$here/Challenge.lean" ;;
  --built) test -s .lake/build/lib/lean/Challenge.olean ;;
  *) exit 2 ;;
esac
LEAN_PATH="$out:$LEAN_PATH" lean "$here/Soundness.lean"
