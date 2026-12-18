#!/bin/sh
set -eu
cd "$(dirname "$0")"
export TMPDIR="${TMPDIR:-/tmp}"
MATHLIB_CACHE="${MATHLIB_CACHE:-.lake}"
LEAN_PATH=""
for dir in "$MATHLIB_CACHE"/packages/*/.lake/build/lib/lean "$MATHLIB_CACHE/build/lib/lean"; do
  if [ -d "$dir" ]; then
    LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$dir"
  fi
done
if [ -z "$LEAN_PATH" ]; then
  echo "Mathlib cache unavailable. Run lake exe cache get or set MATHLIB_CACHE." >&2
  exit 1
fi
export LEAN_PATH
lean="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean}"
if [ ! -x "$lean" ]; then
  lean="$(command -v lean)"
fi
version=$("$lean" --version)
printf '%s\n' "$version"
case "$version" in
  "Lean (version 4.35.0,"*) ;;
  *) echo "Lean 4.35.0 required." >&2; exit 1 ;;
esac
exec "$lean" -j1 -DwarningAsError=true PC5602.lean
