#!/usr/bin/env bash
set -euo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
impl=$(cd -- "$here/../../impl" && pwd)
examples=(flat function_contract dependent dependent_args containers state identity_effect effect_higher_order)
source_dir="$here"
if [[ ${1:-} == --generated ]]; then
  source_dir="$here/generated"
  shift
fi

if (($# > 1)); then
  echo "Usage: $0 [--generated] [example-name]" >&2
  exit 2
fi
if (($# == 1)); then
  found=false
  for name in "${examples[@]}"; do [[ $name == "$1" ]] && found=true; done
  if [[ $found != true ]]; then
    echo "Unknown example '$1'. Choose: ${examples[*]}" >&2
    exit 2
  fi
  examples=("$1")
fi

# Dune discovers the local conteff PPX and conteff.lib in the impl project.
# Stage only these sources within that project; never alter the implementations.
stage=$(mktemp -d "$impl/slide_examples_XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp -- "$source_dir"/*.ml "$source_dir/dune" "$stage/"
staged_name=$(basename -- "$stage")
for name in "${examples[@]}"; do
  printf '\n--- %s ---\n' "$name"
  dune exec --root "$impl" "./$staged_name/$name.exe"
done
