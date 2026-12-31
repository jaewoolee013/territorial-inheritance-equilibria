# Common settings; sourced by the other scripts.  Run them from the folder that contains lean/, reproduction/ and verification/.
set -u
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
LOG=${LOG:-$ROOT/logs}; mkdir -p "$LOG"
JOBS=${JOBS:-4}
stamp(){ echo "$1 $(date -u +%Y-%m-%dT%H:%M:%SZ)"; }
added_names(){ grep -v '^#' "$ROOT/verification/added-theorems.tsv"; }
main_names(){ grep -v '^#' "$ROOT/verification/main-theorems.tsv"; }
