#!/usr/bin/env bash
# Kernel replay of every compiled module of the package, one process per module (Lean's own kernel, shipped tool `leanchecker`).
. "$(dirname "$0")/env.sh"
OUT=$LOG/3-replay.tsv; : > "$OUT"; export OUT
cd "$ROOT/lean"
export LEAN_PATH=$(lake env printenv LEAN_PATH)
one(){ s=$(date +%s); m=$(leanchecker "$1" 2>&1); r=$?; printf '%s\t%s\t%s s\t%s\n' "$1" "$r" "$(( $(date +%s)-s ))" "$(printf '%s' "$m" | tr '\n\t' '  ' | head -c 200)" >> "$OUT"; }
export -f one
{ stamp start; ls -S *.lean | sed 's/\.lean$//' | xargs -P "$JOBS" -I{} bash -c 'one {}'
echo "modules $(ls *.lean | wc -l), replayed $(wc -l < "$OUT"), distinct $(cut -f1 "$OUT" | sort -u | wc -l), exit code 0: $(awk -F'\t' '$2==0' "$OUT" | wc -l), with output: $(awk -F'\t' '$4!=""' "$OUT" | wc -l)"
stamp end; } > "$LOG/3-replay.log" 2>&1
