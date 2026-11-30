#import "/setup.typ": setupdoc
#show: setupdoc

#import "@preview/codly:2.0.0" as codly
#import "@preview/codly-languages:0.1.1": *

#import "/models/language.typ": *
#import "/proofs/setup.typ": appendix-theorem, appendix-lemma, proof, rn
#import "/utils.typ": load-bib, no-ref

#show raw.where(block: true): codly.new
#show: codly.theme("github-light", block: (text: (size: 7pt)))

#show: no-ref

= An OCaml Implementation <chapter-implementation>

We have chosen OCaml as a base language to implement our contract system. The choice was purely because of two things. First, OCaml 5 has support for effect handlers built-in. Second, OCaml has a "macro system" that we can rely on to modify the program. On top of these two reasons is the author's familiarity with the language.

== OCaml Attributes and Rewritters

OCaml does not have a clean "macro system". In fact, OCaml compilation chain allows users to introduce any rewritter defined as a source to source transformation. A rewritter can be any program that takes the whole file source, and returns a (modified) file source. Because there is no restriction, rewritters are free to modify, add, delete source code. However, useful rewritters will try to edit programs with intention. For this purpose, ppxlib#footnote(link("https://ocaml-ppx.github.io/ppxlib/ppxlib/index.html")), a common library is provided for writting rewritters, allowing them to parse and modify source code in Abstract Syntax Tree (AST) objects. OCaml syntax also support rewritters by providing a way to annotate source code places in AST through the use of _attributes_#footnote(link("https://ocaml.org/manual/5.5/attributes.html")). Attributes are enclosed in square brackets, tagged with an identifier and carry "code-like" payloads. Readers familiar with OCaml might have used attributes already, as one of the most commonly used attributes is `[@@deriving show]` to allow structs to be print-able.

== OCaml Contracts as Attributes

Using attributes, we define contracts and our rewritter acts as the compiler as defined. Wrappers can be added manually or automatically with an attribute denoting the wrapper placement. The modified source code might use functions, objects that was not defined previously, therefore we expect users to include our library (`Conteff_lib`) where it contains all extra declarations for compilation and running. All running examples are defined under the header in @ocaml-header.

#figure(caption: "Header Declaration")[
```ocaml
open Conteff_lib
```
] <ocaml-header>

In @ocaml-contract-attributes is the list of some contract attributes syntax. Users attach these attributes to guard a value, function or variable with some contract `c`, which we discuss later on how to write different contract types. To install the wrapper, users only need to attach `%contract_main` to the expression that has contract checking code.

#figure(caption: "Attributes for Contracts", table(
  columns: 2,

  [Attributes], [Meaning],
  [`let[@contract c] x = e`], [Place contract `c` on value/function `x`],
  [`[%contract_main] e`], [Install the contract wrapper on `e`],
  [`let%contract_main f = e`], [Install the contract wrapper on `f`],
  [`[%mon c ~pos:p ~neg:n ~loc:j] e`], [Place contract `c` on `e` with explicit labels],
)) <ocaml-contract-attributes>

Our rewritter supports three main types of contracts, flat, functional, and dependent. Firstly, a flat contract is a function that takes a value and returns boolean. Secondly, since contracts can be nested far inside by the use of functional and dpendent contracts, the structured syntax is recursive: if `c_1,c_2` is a contract, then `c_1 @-> c_2` is a functional contract and `dep c_1 (fun x -> c_2)` is a dependent contract. During the writing of contracts, for brewvity, users can use identifiers to a functions in-scope during compilation, instead of writing the contract code in full.

Because OCaml is a curried-by-default language, we take that same approach to introduce contracts for multi-parameters functions. For functional contracts, the syntax is clear and precise. For dependent contract, the syntax creates a nested structure that is unnatural to the human eyes. We provide a different syntax for dependent contracts that is inspired by Racket's contract macro, `[@contract dep_args [(arg_1, c_1); ...] (fun arg_1 ... -> e)]`. The new syntax is purely for human users, it will be expanded into the nested structure accordingly during the rewriting process before compiling into contract checking code. Below is the example syntax for functional and dependent contracts annotation.

```ocaml
(* this is a functional contract *)
let [@contract c_1 @-> c_2 @-> c_3]
  f x y = e

(* this is a dependent contract *)
let [@contract dep c_1 (fun x -> (dep c_2 (fun y -> c_3)))]
  g x y = e

(* this is a dependent contract with a better syntax *)
let [@contract dep_args [(x,c_1); (y,c_2)] (fun x y -> c_3)]
  h x y = e
```

The macro unwraps functional and dependent contracts with lambdas until flat contract and simply convert it to an effect invocation. Accordingly to our formal model, there is only one effect, defined as in @ocaml-check-effect. Labels are automatically added, and during the lambdas unrolling, labels are swapped in the correct manner.

#figure(caption: [OCaml Contract Checking Effect])[
```ocaml
type label = string
type _ Effect.t +=
  | Check : { pos : label; loc : label; pred : 'a -> bool; value : 'a } -> 'a Effect.t
```
]<ocaml-check-effect>

== Tuple Contracts

Tuple contracts are supported using `[%mon (contract_left, contract_right)]` attribute. It breaks down recursively into monitor(s) for left injection and monitor(s) for right injection and builds a new tuple. Because tuple elements are wrapped with monitors, tuple contracts work with functions as well.

@ocaml-tuple-contracts is a simple example over a tuple of function and value. Line 2 places a contract on the tuple, ensuring that the function returns a negative number. Its invocation on line 3 will blame because the function is returning a positive number.

#figure(caption: [Tuple Contracts])[
```ocaml
let is_neg n = n < 0 in
let f, v = [%mon (any @-> is_neg, is_neg)] (fun () -> 1, -1) in
(f ())
```
] <ocaml-tuple-contracts>

