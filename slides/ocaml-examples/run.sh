#!/usr/bin/env bash
set -euo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
impl=$(cd -- "$here/../../impl" && pwd)
examples=(flat function_contract dependent dependent_args tuple box_contract vector_contract state identity_effect effect_higher_order)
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
  if [[ $name == effect_higher_order ]]; then
    for scenario in run1 run2 run3 run4; do
      case "$scenario" in
        run1|run4) party='Effect_higher_order.main' ;;
        run2) party='Effect_higher_order.run2' ;;
        run3) party='Effect_higher_order.run3' ;;
      esac
      printf '\n  scenario: %s\n' "$scenario"
      if output=$(dune exec --root "$impl" "./$staged_name/$name.exe" -- "$scenario" 2>&1); then
        printf '%s\n' "$output"
        echo "Expected blame for $scenario, but it exited successfully." >&2
        exit 1
      else
        printf '%s\n' "$output"
        if [[ $output != *"Blame(party=\"$party\""* ]]; then
          echo "Expected blame for $party; execution failed for another reason." >&2
          exit 1
        fi
      fi
    done
    continue
  fi
  case "$name" in
    flat) party='Flat.main.invalid' ;;
    function_contract) party='Function_contract.main' ;;
    dependent) party='Dependent.main' ;;
    dependent_args) party='Dependent_args.main' ;;
    tuple) party='Tuple.main.pair' ;;
    box_contract) party='Box_contract.main' ;;
    vector_contract) party='Vector_contract.main' ;;
    state) party='State.main' ;;
    identity_effect) party='Identity_effect.main' ;;
    effect_higher_order) party='Effect_higher_order.main' ;;
    *) party='' ;;
  esac
  if [[ -z $party ]]; then
    dune exec --root "$impl" "./$staged_name/$name.exe"
  else
    # These examples deliberately end with an uncaught blame exception.
    if output=$(dune exec --root "$impl" "./$staged_name/$name.exe" 2>&1); then
      printf '%s\n' "$output"
      echo "Expected blame from $name, but it exited successfully." >&2
      exit 1
    else
      printf '%s\n' "$output"
      if [[ $output != *"Blame(party=\"$party\""* ]]; then
        echo "Expected blame for $party; execution failed for another reason." >&2
        exit 1
      fi
    fi
  fi
done
