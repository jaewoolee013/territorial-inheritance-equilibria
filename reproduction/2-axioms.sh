#!/usr/bin/env bash
# Axioms: (a) #print axioms for every main theorem, (b) the dependency graph read from the compiled constants and searched by graph.py.
. "$(dirname "$0")/env.sh"
exec > "$LOG/2-axioms.log" 2>&1
stamp start
python3 -I "$ROOT/reproduction/scan.py" "$ROOT/lean"; echo "source scan: exit code $?"
T=$(mktemp -d); G=$LOG/graph; mkdir -p "$G"
{ echo "import SP01"; main_names | awk -F'\t' '{print "#check @"$2"\n#print axioms "$2"\n#check @"$4"\n#print axioms "$4}'
  added_names | awk -F'\t' '{print "#check @"$2"\n#print axioms "$2}'; } > "$T/Print.lean"
cd "$ROOT/lean"
lake env lean "$T/Print.lean" > "$LOG/statements.log"; echo "statements: exit code $?"
echo "lines with a metavariable in the printed statements: $(grep -cE '\?m|\?[a-z]+\.[0-9]+|sorry' "$LOG/statements.log")"
echo "axiom lines: $(grep -c 'depends on axioms' "$LOG/statements.log"); distinct: $(grep -o 'depends on axioms.*' "$LOG/statements.log" | sort | uniq -c)"
lake env lean --run "$ROOT/reproduction/Graph.lean" SP01 "$G"; echo "graph: exit code $?"
main_names | awk -F'\t' '{print $1"\t"$2"\n"$1"\t"$4}' > "$T/names.tsv"; added_names | cut -f1,2 >> "$T/names.tsv"
python3 -I "$ROOT/reproduction/graph.py" "$G" "$T/names.tsv" --modules; echo "graph search: exit code $?"
rm -r "$T"; stamp end
