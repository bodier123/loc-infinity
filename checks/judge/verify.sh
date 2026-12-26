#!/usr/bin/env bash
# Invoke from a reviewed checkout on a fresh Linux worker. Never run the
# submitting branch's build scripts. Its only input here is the Solution module tree.
set -euo pipefail

fail() { printf '%s\n' "$*" >&2; exit 1; }
[[ $EUID != 0 ]] || fail 'Run as an unprivileged user'
if [[ $# == 1 && $1 == --controls ]]; then
  gate=control
else
  [[ $# == 2 ]] || fail 'Usage: bash checks/judge/verify.sh scale|werner|w|n12|any COMMIT_SHA'
  case "$1" in scale|werner|w|n12|any) gate=$1 ;; *) fail 'Unknown gate' ;; esac
  [[ $2 =~ ^[a-f0-9]{40}$ ]] || fail 'Expected a full commit SHA'
  submission=$2
fi
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)

repo=$(git -C "$here" rev-parse --show-toplevel)
# Pin just the build inputs. Recreate their root tree even after a squash merge.
project=$(git -C "$repo" --no-replace-objects mktree < "$here/project.tree")
challenge=9cf90d9cdb5213e2c7658daccfe11baf91a31e93b949fa126785668041f8f922
comparator=3927ad383f208ae977c340a91c48ac9b497d2097
exporter=15f6055e299ad5b89345e533cc2192f4cc00f659
nanoda=7aa17cf6d5aca6a298db935f5a317076db2d1e25

# Comparator v4.33 normally passes --best-effort. Require enforcement on
# every child, including both exports. Keep the upstream Unix socket guard.
# The hosted runner may lack Landlock UDP rules. Also block creation of
# IPv4 and IPv6 sockets in the verifier, after dependency setup.
landrun=$(type -P landrun) || fail 'Install landrun first'
landrun=$(realpath -- "$landrun")
guard=(systemd-run --user --wait --pipe --collect --quiet
       '--property=RestrictAddressFamilies=~AF_UNIX AF_INET AF_INET6'
       --property=NoNewPrivileges=yes)
bash "$here/probe.sh" || fail 'Landlock sandbox unavailable'
"${guard[@]}" /usr/bin/python3 -I -c '
import errno
import socket
for family in (socket.AF_UNIX, socket.AF_INET, socket.AF_INET6):
    for kind in (socket.SOCK_STREAM, socket.SOCK_DGRAM):
        try:
            sock = socket.socket(family, kind)
        except OSError as exc:
            if exc.errno not in (errno.EAFNOSUPPORT, errno.EPERM, errno.EACCES):
                raise
        else:
            sock.close()
            raise SystemExit(f"{family.name} {kind.name} socket creation was permitted")
print("Unix, IPv4 and IPv6 stream and datagram socket creation blocked.")
' || fail 'The systemd socket restriction is unavailable'

tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
mkdir "$tmp/project"
git -C "$repo" --no-replace-objects archive "$project" | tar -x -C "$tmp/project"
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
git init -q "$tmp/nanoda"
(
  cd "$tmp/nanoda"
  git fetch -q --depth 1 https://github.com/ammkrn/nanoda_lib "$nanoda"
  git checkout -q --detach "$nanoda"
  cargo build --locked --release --bin nanoda_bin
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

theorem AllCopies.control (ρ : MState (Fin 9 × Fin 17)) (h : localPowersOn ρ)
    (e : ¬ QIT.IsSeparable.{0,0,0} ρ) : ¬ LocEqSep := by sorry
LEAN
  lake --log-level=error build Challenge Merge.AllN.Counterexample Merge.AllN.Criteria
else
  lake --log-level=error build Goal Challenge
fi
lake env bash "$here/proof.sh" --built

compare() {
  cat > comparator.json <<JSON || return 1
{"challenge_module":"Challenge","solution_module":"Solution",
 "theorem_names":["AllCopies.$1"],
 "permitted_axioms":["propext","Classical.choice","Quot.sound"],"enable_nanoda":true}
JSON
  "${guard[@]}" --working-directory="$PWD" --setenv="PATH=$PATH" \
    --setenv="JUDGE_LANDRUN=$landrun" --setenv="COMPARATOR_LANDRUN=$tmp/strict-landrun" \
    --setenv="COMPARATOR_NANODA=$tmp/nanoda/target/release/nanoda_bin" \
    --setenv="COMPARATOR_LEAN4EXPORT=$tmp/tools/.lake/packages/lean4export/.lake/build/bin/lean4export" \
    lake env "$tmp/tools/.lake/build/bin/comparator" comparator.json
}

if [[ $gate == control ]]; then
  # Exercise real definitions. This conditional theorem is never an entry gate.
  git init -q "$tmp/control"
  mkdir "$tmp/control/Solution"
  cat > "$tmp/control/Solution/Helper.lean" <<'LEAN'
import Merge.AllN.Dimensions
open Werner Werner.Merge
theorem from_counterexample (ρ : MState (Fin 9 × Fin 17)) (h : localPowersOn ρ)
    (e : ¬ QIT.IsSeparable.{0,0,0} ρ) : ¬ LocEqSep :=
  fun eq => e ((eq ρ).mp h)
LEAN
  cat > "$tmp/control/Solution.lean" <<'LEAN'
import Solution.Helper
open Werner Werner.Merge
theorem AllCopies.control (ρ : MState (Fin 9 × Fin 17)) (h : localPowersOn ρ)
    (e : ¬ QIT.IsSeparable.{0,0,0} ρ) : ¬ LocEqSep :=
  from_counterexample ρ h e
LEAN
  echo 'This file must be ignored' > "$tmp/control/lakefile.toml"
  git -C "$tmp/control" add .
  git -C "$tmp/control" -c user.name=Test -c user.email=test@example.invalid commit -qm control
  python3 -I "$here/stage.py" "$tmp/control" "$(git -C "$tmp/control" rev-parse HEAD)"
  compare control

  reject() {
    if compare "$1" > "$tmp/rejected" 2>&1; then fail "Comparator accepted the $1 negative control"; fi
    grep -F "$2" "$tmp/rejected" || { tail -30 "$tmp/rejected"; exit 1; }
  }
  cat > Solution.lean <<'LEAN'
import Merge.State
theorem AllCopies.n12 : ¬ Werner.Merge.LocEqSep8 := by sorry
LEAN
  reject n12 "Illegal axiom detected: 'sorryAx'"
  cat > Solution.lean <<'LEAN'
import Merge.AllN.Dimensions
theorem AllCopies.any : True := trivial
LEAN
  reject any "Challenge and solution theorem statement do not match: 'AllCopies.any'"
  echo 'Controls passed. No research result submitted.'
  exit 0
fi

python3 -I "$here/stage.py" "$repo" "$submission"
# Untrusted elaborators can print arbitrary text. Only a zero exit status
# from the guarded Comparator process can produce an acceptance message.
if ! compare "$gate" > "$tmp/output" 2>&1; then
  fail "Comparator did not certify AllCopies.$gate"
fi
printf 'Comparator accepted AllCopies.%s\n' "$gate"
