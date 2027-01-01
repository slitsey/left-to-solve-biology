#!/bin/bash
# Run from the root of the repository, after `lake exe cache get` and building the statement (see README.md).
# Compiles every file once, in import order; compiled files go to the folder given as $1. Can be stopped and restarted.
set -e
here="$(cd "$(dirname "$0")" && pwd)"; mkdir -p "$1"; out="$(cd "$1" && pwd)"
path="$(lake env printenv LEAN_PATH)"
for m in $(python3 "$here/order.py"); do
  [ -f "$out/$m.olean" ] && continue
  mkdir -p "$out/$(dirname "$m")"; echo "$m"
  (cd "$here" && LEAN_PATH="$out:$path" lean -o "$out/$m.olean" "$m.lean")
done
