#!/usr/bin/env bash
# Run after fetching the pinned Mathlib cache. Only the named targets are built.
set -euo pipefail
cd -- "$(dirname -- "$0")"

case "${1:-}" in
  finiteness) config=comparator.json ;;
  omega-two)  config=comparator-omega-two.json ;;
  *) printf 'Usage: %s {finiteness|omega-two} [receipt-directory]\n' "$0" >&2; exit 2 ;;
esac
out=${2:-.lake/verification/$1}
mkdir -p -- "$out"
toolchain_lean=$(elan which lean)
export PATH="$(dirname -- "$toolchain_lean"):$PATH"

# Use the same names for builds, statement dumps and the axiom audit as for Comparator.
python3 -B - "$config" > "$out/targets.txt" <<'PY'
import json
import sys
with open(sys.argv[1], encoding="utf-8") as stream:
    config = json.load(stream)
if set(config["permitted_axioms"]) != {"propext", "Classical.choice", "Quot.sound"}:
    raise SystemExit("Unexpected axiom allowlist")
if config["external_kernels"] != {"con-ron": ["con-ron"], "nanoda": ["nanoda_bin"]}:
    raise SystemExit("Unexpected kernel configuration")
if not config["theorem_names"]:
    raise SystemExit("Comparator needs at least one theorem")
if config["definition_names"] != ["OeisA224.a"]:
    raise SystemExit("Missing square-count definition")
print(config["challenge_module"], config["solution_module"], *config["theorem_names"], sep="\n")
PY
mapfile -t targets < "$out/targets.txt"
challenge=${targets[0]}
solution=${targets[1]}
names=("${targets[@]:2}")
if [[ $1 == omega-two ]]; then
  lake build OmegaTwo 2>&1 | tee "$out/OmegaTwo.build.log"
fi

for module in "$challenge" "$solution"; do
  lake build "$module" 2>&1 | tee "$out/$module.build.log"
  {
    printf 'import %s\nset_option pp.all true\n#print OeisA224.a\n' "$module"
    printf '#check @%s\n' "${names[@]}"
  } | lake env lean --stdin > "$out/$module.pp.all"
  for name in "${names[@]}"; do
    if ! grep -Fq -- "$name" "$out/$module.pp.all"; then
      printf 'Missing statement for %s in %s\n' "$name" "$module" >&2
      exit 1
    fi
  done
done
diff -u "$out/$challenge.pp.all" "$out/$solution.pp.all" | tee "$out/statements.diff"
{
  printf 'import %s\n' "$solution"
  printf '#print axioms %s\n' "${names[@]}" OeisA224.a
} | lake env lean --stdin | tee "$out/axioms.txt"
python3 -B - "$out/axioms.txt" "${names[@]}" OeisA224.a <<'PY'
from pathlib import Path
import re
import sys
text = Path(sys.argv[1]).read_text(encoding="utf-8")
for name in sys.argv[2:]:
    result = re.search(
        "'" + re.escape(name) + r"'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        text,
    )
    if result is None:
        raise SystemExit(f"No axiom report for {name}")
    used = {s.strip() for s in (result.group(1) or "").split(",") if s.strip()}
    extra = used - {"propext", "Classical.choice", "Quot.sound"}
    if extra:
        raise SystemExit(f"Unexpected axioms for {name}: {sorted(extra)}")
PY

lake comparator --config "$config" 2>&1 | tee "$out/comparator.log"
for label in 'con-ron' 'nanoda' 'Lean default'; do
  if ! grep -Fq -- "$label kernel accepts the solution" "$out/comparator.log"; then
    printf 'Missing acceptance message for %s\n' "$label" >&2
    exit 1
  fi
done
grep -Fq -- 'Your solution is okay!' "$out/comparator.log"
