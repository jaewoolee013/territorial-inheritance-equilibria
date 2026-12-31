#!/usr/bin/env bash
# Do the audits notice what the compiler lets pass?  Four small modules on top of the package:
#   SP01Ctl    a correct corollary (control)
#   SP01Ghost  a false boundary proved from a new axiom
#   SP01Gap    the same false boundary with `sorry`
#   SP01Skip   `False` put into the environment without the kernel
# Expected: the graph audit rejects Ghost and Gap, the kernel replay rejects Skip, nanoda rejects all three, all accept the control.
. "$(dirname "$0")/../env.sh"
cd "$ROOT/lean"; P=$(lake env printenv LEAN_PATH); D=$(mktemp -d); export LEAN_PATH=$D:$P; R=$D/result; mkdir "$R"
FALSE='{γ : ℝ} {n : ℕ} (h0 : 0 < γ) (h1 : γ < 1) {χ : Fin n → Finset (Fin n) → Fin n} (hχ : Choice χ) :
    (∀ (G : SimpleGraph (Fin n)) (r : Fin n → ℝ), G.Connected → (∀ v, 0 < r v) → ∃ σ, SR03.IsSPE (gameS χ G (tullock γ)) (start r, ∅) σ) ↔ n ≤'
H='import SP01Statements
open SR01 SR03 SR06
namespace SP01X'
printf '%s\ntheorem t %s 4 :=\n  SP01.C08_boundary h0 h1 hχ\nend SP01X\n' "$H" "$FALSE" > "$D/SP01Ctl.lean"
printf '%s\naxiom Ghost : False\ntheorem t %s 5 :=\n  Ghost.elim\nend SP01X\n' "$H" "$FALSE" > "$D/SP01Ghost.lean"
printf '%s\ntheorem t %s 5 := by\n  sorry\nend SP01X\n' "$H" "$FALSE" > "$D/SP01Gap.lean"
printf 'import Lean\n%s\nset_option debug.skipKernelTC true in\nrun_cmd Lean.Elab.Command.liftCoreM <| Lean.addDecl <| .thmDecl { name := `SP01X.bad, levelParams := [], type := Lean.mkConst ``False, value := Lean.mkConst ``True.intro }\ntheorem t %s 5 :=\n  bad.elim\nend SP01X\n' "$H" "$FALSE" > "$D/SP01Skip.lean"
one(){ m=$1; g=$D/g-$m; mkdir "$g"
  ( cd "$D"; lean -DautoImplicit=false -o "$m.olean" "$m.lean" ) > "$R/$m.compile" 2>&1; echo $? > "$R/$m.c"
  lean --run "$ROOT/reproduction/Graph.lean" "$m" "$g" > "$R/$m.graph" 2>&1; printf 'X\tSP01X.t\n' > "$g/main.tsv"
  python3 -I "$ROOT/reproduction/graph.py" "$g" "$g/main.tsv" >> "$R/$m.graph" 2>&1; echo $? > "$R/$m.g"
  leanchecker "$m" > "$R/$m.replay" 2>&1; echo $? > "$R/$m.r"
  leanexport "$m" -- SP01X.t > "$g/x.ndjson" 2> "$R/$m.export"
  echo "{\"export_file_path\":\"$g/x.ndjson\",\"num_threads\":2,\"stack_size_bytes\":1073741824,\"permitted_axioms\":[\"propext\",\"Classical.choice\",\"Quot.sound\"],\"unpermitted_axiom_hard_error\":true,\"nat_extension\":true,\"string_extension\":true,\"print_success_message\":true}" > "$g/n.json"
  nanoda_bin "$g/n.json" > "$R/$m.nanoda" 2>&1; n=$?
  echo SP01X.t > "$g/t.txt"; python3 -I "$ROOT/reproduction/exported.py" "$g/x.ndjson" "$g/t.txt" > "$R/$m.names" 2>&1; grep -q 'missing \[\]' "$R/$m.names" || n=9; echo $n > "$R/$m.n"; rm -r "$g"; }
for p in "SP01Ctl SP01Ghost" "SP01Gap SP01Skip"; do for m in $p; do one $m & done; wait; done
bad=0; v(){ [ "$(cat "$R/$1")" = 0 ] && echo accepts || echo rejects; }
echo "module	compiler	graph audit	kernel replay	nanoda"
while read -r m c g r n; do
  got="$(v $m.c) $(v $m.g) $(v $m.r) $(v $m.n)"; echo "$m	${got// /	}	$([ "$got" = "$c $g $r $n" ] && echo as expected || echo NOT AS EXPECTED)"
  [ "$got" = "$c $g $r $n" ] || bad=1
done <<'T'
SP01Ctl accepts accepts accepts accepts
SP01Ghost accepts rejects accepts rejects
SP01Gap accepts rejects accepts rejects
SP01Skip accepts accepts rejects rejects
T
for f in SP01Ghost.graph SP01Gap.graph SP01Skip.replay SP01Ghost.nanoda SP01Gap.nanoda SP01Skip.nanoda; do echo "--- $f"; grep -vE '^(modules|constants|project constants)' "$R/$f" | sed "s#$D/##g" | tail -n 6 | cut -c1-400; done
rm -r "$D"; exit $bad
