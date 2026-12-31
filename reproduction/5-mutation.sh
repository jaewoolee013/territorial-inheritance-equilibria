#!/usr/bin/env bash
# Error injection: changed statements must be rejected (mutation/mutate.py), their negations are proved where that is claimed
# (mutation/Witness.lean), and the audits must notice an added axiom, a gap and a declaration that skipped the kernel (mutation/detect.sh).
. "$(dirname "$0")/env.sh"
exec > "$LOG/5-mutation.log" 2>&1
stamp start
cd "$ROOT/lean"; P=$(lake env printenv LEAN_PATH); T=$(mktemp -d)
lake env lean "$ROOT/reproduction/mutation/Witness.lean"; echo "witness: exit code $?"
python3 -I "$ROOT/reproduction/mutation/mutate.py" "$ROOT/lean" "$P" "$(command -v lean)" "$T" 2; echo "mutation: exit code $?"
bash "$ROOT/reproduction/mutation/detect.sh"; echo "detectors: exit code $?"
rm -r "$T"; stamp end
