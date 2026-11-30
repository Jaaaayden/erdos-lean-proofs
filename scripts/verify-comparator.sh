#!/usr/bin/env bash
set -euo pipefail

# Judge each Solution against its Challenge the way Palomar does: with the
# `lake comparator` that ships in this project's own toolchain, replaying the
# proof through Lean's kernel and the toolchain's bundled independent kernels
# (NanoDa and con-ron).
#
# Adapted from PalomarRegistry/PalomarTemplate's scripts/verify-comparator.sh
# (Apache-2.0) to check several configurations, one per problem.
#
# Usage: scripts/verify-comparator.sh [comparator/erdosN.json ...]
# With no arguments, every comparator/*.json is checked.
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"

for required_command in bwrap lake lean python3; do
  if ! command -v "$required_command" >/dev/null 2>&1; then
    echo "error: $required_command is required to run lake comparator" >&2
    exit 1
  fi
done

toolchain=$(tr -d '[:space:]' < lean-toolchain)
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  if [ ! -x "$prefix/bin/$tool" ]; then
    echo "error: toolchain $toolchain does not bundle $tool" >&2
    echo "Palomar requires leanprover/lean4:v4.35.0-rc2 or later" >&2
    exit 1
  fi
done

if [ "$#" -eq 0 ]; then
  set -- comparator/*.json
fi

lake exe cache get

failed=0
for source in "$@"; do
  echo "=== $source"
  config=$(mktemp "${TMPDIR:-/tmp}/palomar-comparator.XXXXXX")
  # Palomar ignores `enable_nanoda` and rejects `external_kernels` in a
  # submitted config: it registers the toolchain's bundled kernels itself.
  python3 - "$source" "$config" "$prefix" <<'PY'
import json
import pathlib
import sys

source, destination, prefix = sys.argv[1:]
try:
    config = json.loads(pathlib.Path(source).read_text(encoding="utf-8"))
except (OSError, UnicodeError, json.JSONDecodeError) as error:
    print(f"error: cannot read valid Comparator config {source}: {error}", file=sys.stderr)
    raise SystemExit(1)
if not isinstance(config, dict):
    print(f"error: {source} must contain one JSON object", file=sys.stderr)
    raise SystemExit(1)
if "external_kernels" in config:
    print(f"error: {source}: external_kernels is not a submitter field; Palomar rejects it", file=sys.stderr)
    raise SystemExit(1)
config.pop("enable_nanoda", None)
config["external_kernels"] = {
    "nanoda": [f"{prefix}/bin/nanoda_bin"],
    "con-ron": [f"{prefix}/bin/con-ron"],
}
pathlib.Path(destination).write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
PY
  if lake comparator --config "$config"; then
    echo "=== $source: passed"
  else
    echo "=== $source: FAILED" >&2
    failed=1
  fi
  rm -f "$config"
done
exit "$failed"
