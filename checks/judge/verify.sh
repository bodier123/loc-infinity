#!/usr/bin/env bash
# Invoke from a reviewed checkout on a fresh Linux worker. Never run the
# submitting branch's build scripts. Its only input here is one source file.
set -euo pipefail

fail() { printf '%s\n' "$*" >&2; exit 1; }
[[ $EUID != 0 ]] || fail 'Run as an unprivileged user'
if [[ $# == 1 && $1 == --controls ]]; then
  gate=control
else
  [[ $# == 2 ]] || fail 'Usage: bash checks/judge/verify.sh scale|werner|w|n12 Solution.lean'
  case "$1" in scale|werner|w|n12) gate=$1 ;; *) fail 'Unknown gate' ;; esac
  [[ -f $2 && ! -L $2 ]] || fail 'Expected a regular Lean source file'
  source_file=$(realpath -- "$2")
fi
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)

# The project pins Lean, Mathlib, QuantumLib and the definitions in Merge.State.
project=7f0dbebd907528a0a06e9c7179a4c8887035cabe
challenge=58658075fe1b57c373a492536b32a5ac62f454825dfbec3e9782b62979156459
comparator=3927ad383f208ae977c340a91c48ac9b497d2097
exporter=15f6055e299ad5b89345e533cc2192f4cc00f659

# Comparator v4.33 normally passes --best-effort. Require enforcement on
# every child, including both exports. Apply the upstream AF_UNIX guard.
landrun=$(type -P landrun) || fail 'Install landrun first'
landrun=$(realpath -- "$landrun")
guard=(systemd-run --user --wait --pipe --collect --quiet
       --property=RestrictAddressFamilies=~AF_UNIX --property=NoNewPrivileges=yes)
bash "$here/probe.sh" || fail 'Landlock sandbox unavailable'
"${guard[@]}" /usr/bin/python3 -I -c '
import socket
try:
    socket.socket(socket.AF_UNIX)
except OSError:
    pass
else:
    raise SystemExit("AF_UNIX is available")
' || fail 'The systemd socket restriction is unavailable'

tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
mkdir "$tmp/project"
git -C "$here/../.." --no-replace-objects archive "$project" | tar -x -C "$tmp/project"
cp -- "$here/Challenge.lean" "$tmp/project/Challenge.lean"
cd "$tmp/project"
printf '%s  Challenge.lean\n' "$challenge" | sha256sum -c -
cat >> lakefile.toml <<'LAKE'

[[lean_lib]]
name = "Challenge"

[[lean_lib]]
name = "Solution"
LAKE
git clone --quiet --depth 1 --branch v4.33.0 https://github.com/leanprover/comparator "$tmp/tools"
(
  cd "$tmp/tools"
  [[ $(git rev-parse HEAD) == "$comparator" ]] || fail 'Unexpected Comparator revision'
  lake build comparator lean4export
  [[ $(git -C .lake/packages/lean4export rev-parse HEAD) == "$exporter" ]] ||
    fail 'Unexpected exporter revision'
)
cat > "$tmp/strict-landrun" <<'STRICT'
#!/bin/bash
set -eu
[[ $1 == --best-effort ]] || exit 1
shift
exec "$JUDGE_LANDRUN" "$@"
STRICT
chmod 700 "$tmp/strict-landrun"

# No imported solution or prebuilt file from the submitter is trusted.
lake exe cache get
if [[ $gate == control ]]; then
  cat >> Challenge.lean <<'LEAN'

theorem AllCopies.control (ρ : MState Pair) (h : localPowers ρ)
    (e : ¬ QIT.IsSeparable.{0,0,0} ρ) : ¬ LocEqSep8 := by sorry
LEAN
  lake --log-level=error build Challenge
else
  lake --log-level=error build Goal Challenge
fi

compare() {
  cat > comparator.json <<JSON
{"challenge_module":"Challenge","solution_module":"Solution",
 "theorem_names":["AllCopies.$1"],
 "permitted_axioms":["propext","Classical.choice","Quot.sound"],"enable_nanoda":false}
JSON
  "${guard[@]}" --working-directory="$PWD" --setenv="PATH=$PATH" \
    --setenv="JUDGE_LANDRUN=$landrun" --setenv="COMPARATOR_LANDRUN=$tmp/strict-landrun" \
    --setenv="COMPARATOR_LEAN4EXPORT=$tmp/tools/.lake/packages/lean4export/.lake/build/bin/lean4export" \
    lake env "$tmp/tools/.lake/build/bin/comparator" comparator.json
}

if [[ $gate == control ]]; then
  # Exercise real definitions. This conditional theorem is never an entry gate.
  cat > Solution.lean <<'LEAN'
import Merge.State
open Werner Werner.Merge
theorem AllCopies.control (ρ : MState Pair) (h : localPowers ρ)
    (e : ¬ QIT.IsSeparable.{0,0,0} ρ) : ¬ LocEqSep8 :=
  fun eq => e ((eq ρ).mp h)
LEAN
  compare control
  cat > Solution.lean <<'LEAN'
import Merge.State
theorem AllCopies.n12 : ¬ Werner.Merge.LocEqSep8 := by sorry
LEAN
  if compare n12 > "$tmp/rejected" 2>&1; then fail 'Comparator accepted an unfinished proof'; fi
  grep -F "Illegal axiom detected: 'sorryAx'" "$tmp/rejected" || { tail -30 "$tmp/rejected"; exit 1; }
  echo 'Controls passed. No research result submitted.'
  exit 0
fi

cp -- "$source_file" Solution.lean
sha256sum Solution.lean
# Untrusted elaborators can print arbitrary text. Only a zero exit status
# from the guarded Comparator process can produce an acceptance message.
if ! compare "$gate" > "$tmp/output" 2>&1; then
  fail "Comparator did not certify AllCopies.$gate"
fi
printf 'Comparator accepted AllCopies.%s\n' "$gate"
