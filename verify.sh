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

# Validate the schema-clean comparator config and inject external kernels only into a runtime copy.
python3 -B - "$config" "$out/kernel-config.json" > "$out/targets.txt" <<'PY'
import json
import pathlib
import re
import sys

with open(sys.argv[1], encoding="utf-8") as stream:
    config = json.load(stream)

expected_keys = {
    "challenge_module",
    "solution_module",
    "theorem_names",
    "definition_names",
    "permitted_axioms",
}
if set(config) != expected_keys:
    raise SystemExit(f"Unexpected Comparator keys in {sys.argv[1]}: {sorted(config)}")
if "external_kernels" in config:
    raise SystemExit(f"external_kernels must not appear in {sys.argv[1]}")
if set(config["permitted_axioms"]) != {"propext", "Classical.choice", "Quot.sound"}:
    raise SystemExit("Unexpected axiom allowlist")
if not config["theorem_names"]:
    raise SystemExit("Comparator needs at least one theorem")
if config["definition_names"] != ["OeisA224.a"]:
    raise SystemExit("Missing square-count definition")

challenge_file = pathlib.Path(config["challenge_module"] + ".lean")
ch_text = challenge_file.read_text(encoding="utf-8")
ch_imports = re.findall(r"(?m)^(?:public |meta )?import (.*)$", ch_text)
if ch_imports != ["Mathlib"]:
    raise SystemExit(f"{challenge_file} must import only Mathlib; got {ch_imports}")
if len(ch_text.splitlines()) >= 1000 or len(ch_text.encode("utf-8")) >= 100 * 1024:
    raise SystemExit(f"{challenge_file} exceeds size limits")

for proof_file in ("SquareCounts.lean", "RatioLimits.lean", "Solution.lean",
                   "OmegaTwo.lean", "PrimeCases.lean", "OmegaTwoSolution.lean"):
    txt = pathlib.Path(proof_file).read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|sorryAx|native_decide|ofReduceBool|trustCompiler|axiom)\b", txt):
        raise SystemExit(f"Forbidden token in {proof_file}")

runtime = dict(config)
runtime["external_kernels"] = {"con-ron": ["con-ron"], "nanoda": ["nanoda_bin"]}
pathlib.Path(sys.argv[2]).write_text(json.dumps(runtime, indent=2) + "\n", encoding="utf-8")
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
  if [[ "$module" == "$solution" ]] && grep -E 'warning:|declaration uses' "$out/$module.build.log"; then
    printf 'Warning or sorry detected in %s build log\n' "$module" >&2
    exit 1
  fi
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
  printf 'import %s\n' "$challenge"
  printf '#print axioms OeisA224.a\n'
} | lake env lean --stdin > "$out/challenge_def_axioms.txt"

{
  printf 'import %s\n' "$solution"
  printf '#print axioms %s\n' "${names[@]}" OeisA224.a
} | lake env lean --stdin | tee "$out/axioms.txt"

python3 -B - "$out/challenge_def_axioms.txt" "$out/axioms.txt" "${names[@]}" OeisA224.a <<'PY'
from pathlib import Path
import re
import sys

def check_report(text, target_names):
    for name in target_names:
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

check_report(Path(sys.argv[1]).read_text(encoding="utf-8"), ["OeisA224.a"])
check_report(Path(sys.argv[2]).read_text(encoding="utf-8"), sys.argv[3:])
PY

lake comparator --config "$out/kernel-config.json" 2>&1 | tee "$out/comparator.log"
for label in 'con-ron' 'nanoda' 'Lean default'; do
  if ! grep -Fq -- "$label kernel accepts the solution" "$out/comparator.log"; then
    printf 'Missing acceptance message for %s\n' "$label" >&2
    exit 1
  fi
done
grep -Fq -- 'Your solution is okay!' "$out/comparator.log"
