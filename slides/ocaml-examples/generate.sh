#!/usr/bin/env bash
set -euo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
impl=$(cd -- "$here/../../impl" && pwd)
out="$here/generated"
examples=(flat function_contract dependent dependent_args tuple box_contract vector_contract state identity_effect effect_higher_order)
mkdir -p "$out"

for name in "${examples[@]}"; do
  tmp=$(mktemp "$out/.${name}.XXXXXXXX")
  if dune exec --root "$impl" tests/expand/pp.exe -- --impl "$here/$name.ml" > "$tmp"; then
    mv -- "$tmp" "$out/$name.ml"
  else
    rm -f -- "$tmp"
    exit 1
  fi
  printf 'Generated %s\n' "$out/$name.ml"
done
