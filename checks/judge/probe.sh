#!/usr/bin/env bash
# Require both a successful permitted write and an actual Landlock denial.
set -euo pipefail
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
mkdir "$dir/allowed"
printf original > "$dir/blocked"
landrun --ro / --rw /dev --rwx "$dir/allowed" --ldd --add-exec -- \
  /bin/bash --noprofile --norc -ec '
    printf allowed > "$1/allowed/file"
    if printf forbidden > "$1/blocked" 2>/dev/null; then exit 1; fi
  ' probe "$dir"
[[ $(cat "$dir/allowed/file") == allowed && $(cat "$dir/blocked") == original ]]
echo 'Landlock enforced the write boundary.'
