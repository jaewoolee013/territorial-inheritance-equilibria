#!/usr/bin/env bash
# Checks the source hashes and builds every module of the package from an empty build folder.
. "$(dirname "$0")/env.sh"
exec > "$LOG/1-build.log" 2>&1
stamp start
cd "$ROOT" && sha256sum -c --quiet verification/lean-sha256.txt; echo "source hashes: exit code $?"
cd "$ROOT/lean"
echo "compiled package modules before the build: $(find .lake/build -name '*.olean' 2>/dev/null | wc -l)"
lean --version; lake --version
git -C .lake/packages/mathlib rev-parse HEAD
LEAN_NUM_THREADS=$JOBS MATHLIB_NO_CACHE_ON_UPDATE=1 lake build; echo "lake build: exit code $?"
echo "compiled package modules after the build: $(find .lake/build/lib -name '*.olean' | wc -l) of $(ls *.lean | wc -l)"
stamp end
