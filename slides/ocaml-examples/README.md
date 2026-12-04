# Runnable OCaml slide examples

These are complete programs corresponding to the OCaml examples in the defense slides. They use the **local** `impl/` project's `conteff` PPX and `conteff.lib`; no installed copy of the library is required. `state.ml`, `identity_effect.ml`, and `effect_higher_order.ml` are adapted from the corresponding examples in `impl/examples/`.

Requirements: the OCaml 5 and Dune environment and dependencies required by `impl/` (see `impl/README.md`). From the repository root, run all examples:

```sh
./slides/ocaml-examples/run.sh
```

Or run one, for example:

```sh
./slides/ocaml-examples/run.sh dependent_args
./slides/ocaml-examples/run.sh effect_higher_order
```

This directory is a standalone Dune project. Its single `dune` file uses `copy_files#` to copy the local `impl/` runtime, PPX, and PPX driver sources into this project’s build tree, preserving source locations, and declares the corresponding libraries and executable. The script builds and runs the examples here; it does not stage files inside `impl/`. Build artifacts are kept in `slides/ocaml-examples/_build/`. The flat, function, dependent, tuple, box, vector, state, and effect examples deliberately end with an uncaught blame exception; the script checks the expected blame party and continues. Running those executables directly exits nonzero.

| File | Slide example |
|---|---|
| `flat.ml` | Named and inline flat predicates |
| `function_contract.ml` | Higher-order callback with domain and range checks |
| `dependent.ml` | Higher-order callback with a dependent result contract using `dep` |
| `dependent_args.ml` | Higher-order callback with two dependent arguments using `dep_args` |
| `tuple.ml` | Tuple contract on a function and a value |
| `box_contract.ml` | Box write contract |
| `vector_contract.ml` | Vector write contract |
| `state.ml` | Nondecreasing input state |
| `identity_effect.ml` | Effect request and response checks |
| `effect_higher_order.ml` | Function-valued effect request and response; four independently executed blame scenarios |

## PPX-generated OCaml

The [`generated/`](generated/) directory contains PPX-generated OCaml for each source example. The generator builds a local copy of the `impl/tests/expand/pp.ml` driver using the same `copy_files#` setup. Regenerate all snapshots after changing a source or the PPX:

```sh
./slides/ocaml-examples/generate.sh
```

To compile and run the generated output **without running the PPX again**, use:

```sh
./slides/ocaml-examples/run.sh --generated
./slides/ocaml-examples/run.sh --generated dependent_args
```

Generated programs still link to the copied local `conteff_lib` runtime. The generated directory's Dune configuration deliberately omits the PPX preprocessing stanza.
