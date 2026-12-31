#!/usr/bin/env bash
# Exports the main theorems with everything they use (Mathlib and core included) and checks the export with two checkers that do not use
# Lean's kernel: nanoda (Rust) and con-leche.  Both are shipped with the pinned toolchain.
. "$(dirname "$0")/env.sh"
exec > "$LOG/4-independent.log" 2>&1
stamp start
X=${EXPORT:-$LOG/export.ndjson}
cd "$ROOT/lean"
lake env leanexport SP01 -- $(main_names | cut -f2,4) $(added_names | cut -f2) > "$X"; echo "export: exit code $?, $(stat -c %s "$X") bytes, sha256 $(sha256sum "$X" | cut -d' ' -f1)"
main_names | cut -f2,4 | tr '\t' '\n' > "$X.names"; added_names | cut -f2 >> "$X.names"; python3 -I "$ROOT/reproduction/exported.py" "$X" "$X.names"; echo "names in the export: exit code $?"
cat > "$X.json" <<J
{"export_file_path":"$X","num_threads":$JOBS,"stack_size_bytes":1073741824,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"print_success_message":true}
J
nanoda_bin "$X.json"; echo "nanoda: exit code $?"
con-leche --jobs="$JOBS" "$X"; echo "con-leche: exit code $?"
stamp end
