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

= An Extension to the OCaml Implementation

== Boxes and Vectors Contracts

Our library provide two types `Box` and `Vector` that is native to our contract system. Users can write contracts on these types. Internally, they are represented as OCaml records of functions. A box is a record with two functions get and set as in @ocaml-box, and is created using `Box.create`. Users _should_ only use the box by its interface `Box.get` and `Box.set`. Because these are functions, a box contract `[%mon box contract]` attribute applies the functional contracts on the record's functions. Similarly for vectors, their records have three functions `length,get,set` as in @ocaml-vector and created by `Vector.create`, using a default value, or `Vector.of_list`, using a list as initializer. The interface is the three functions `Vector.length,Vector.get,Vector.set`. The vector contract `[%mon vector contract]` attribute applies the functional contracts on the record's functions.

#figure(caption: [OCaml Box])[
```ocaml
(* Box.ml *)
type 'a t = { get : unit -> 'a; set : 'a -> unit }
let get b = b.get ()
let set b v = b.set v
```
] <ocaml-box>


#figure(caption: [OCaml Vector])[
```ocaml
(* Vector.ml *)
type 'a t = { length : int; get : int -> 'a; set : int -> 'a -> unit }
let length v = v.length
let get v i = v.get i
let set v i x = v.set i x
let to_list v = List.init v.length v.get
```
] <ocaml-vector>

@ocaml-box-contract shows how box contract is used. Line 2 creates a box using `Box.create` applied to a initial value. This box is then protected by `[%mon box is_pos]`, therefore set must be applied with positive numbers, and get must return positive numbers. Line 3 calls `Box.set` with the protected box and a non-positive number. The contract catches and throws a blame.

#figure(caption: [Box Contracts])[
```ocaml
let is_pos n = n > 0 in
let b = [%mon box is_pos] (Box.create 1) in
Box.set b (-1);
```
] <ocaml-box-contract>

@ocaml-vector-contract shows how vector contract is used. Line 2 creates a vector using `Vector.create` to construct a vector of 3 values with default value `1`. This vector is protected under a contract `[%mon vector is_pos]` that ensures get/set vector elements are positive. Line 3 tries to set the vector's element at index 2 with a negative number. The contract catches and throws a blame.

#figure(caption: [Vector Contracts])[
```ocaml
let is_pos n = n > 0 in
let v = [%mon vector is_pos] (Vector.create 3 1)
Vector.set v 2 (-4))
```
] <ocaml-vector-contract>


== States encoding contracts

// Our OCaml model also implement contract states, which we briefly introduced in @compiler-formal-states.

For this to work, we provide attributes to declare contract states, `%%contract_states`; and a wrapper attribute with states initialization, `%contract_main_states`. Declaring contract states are a series of let binding expressions, with their names, types and initial value. For each state declaration, the rewritter automatically generate two new effects, `%contract_get_*` and `%contract_set_*`. When writing the contracts, users can use these attributes to obtain or modify the states. Due to the limitation of OCaml rewritter, these states are only available when the whole program is in a single file if using `%contract_main_states`. Otherwise, users can manually write the wrapper to provide all possible states.


Because states are controlled using effects, and the macro system does not decouple contract effects from main program effects, users can call these effects. Technically, our rewritter can try to limit the usage of these `%contract_get_*,%contract_set_*` attributes to contract checking code if we can identify contract checking code. However, since contracts can be an identifier of some function, we find that distinction undesirable.

@ocaml-example-contract-states illustrates a simple example where a state is used to record inputs to the same function. Line 1 defines the contract state `previous` using `[%%contract_states]`. The rewritter takes the state definition and uses it to initialize the states in handler invocation at line 9 with `%contract_main_states`. Lines 2-7 define the contract code function `nondecreasing`. The contract function gets the state using `[%contract_get_previous]`, then checks it against the contract's input, if the input increases then sets the state using `[%contract_set_previous]` and returns true; otherwise returns false. Line 8 defines a function protected with a function contract having a domain contract as `nondecreasing`, ensuring the input to the function between each sequential calls is strictly increasing.

#figure(caption: "OCaml Implementation Contract States")[
```ocaml
[%%contract_states let previous : int option = None]
let nondecreasing input =
  match [%contract_get_previous] with
  | Some previous when input < previous -> false
  | _ ->
      [%contract_set_previous (Some input)];
      true
let[@contract nondecreasing @-> Contract.any] process input = input * 2
let () = [%contract_main_states]
    (List.iter
       (fun input ->
         try Printf.printf "%d -> %d\n" input (process input)
         with Contract.Blame _ -> Printf.printf "%d -> rejected\n" input)
       [ 1; 3; 3; 2; 5 ])
```
] <ocaml-example-contract-states>

== Effectful Contracts

We implemented Main-Effect Contracts using the attribute

`[@effect_contract EffectName (domain |> codomain)]`.

This is expanded into a handler capturing the effect `EffectName`, checking the domain contract, executing the effect again, and on effect returns, checking the codomain contract. This attribute is attached to a value $e$, which the rewritter converts into a _thunk_ `fun () -> e` and applies it to the handler. Upon running if the value executes a the captured effect, then it will be caught by the contract-installed-handler first.

@ocaml-example-contract-effect illustrates a simple example. Line 1 defines the effect `Identity`, with its handler in lines 2-9. Line 12 defines a function that is protected under an Main-Effect Contract. The effect invocation must satisfies the input contract `input_in_range` and `output_in_range`. These ranges have a misalignment to demonstrate cases where the effect's input failure, and effect's output failure.

#figure(caption: "OCaml Implementation Main-Effect Contracts")[
```ocaml
type _ Effect.t += Identity : int -> int Effect.t
let handle_identity body =
  Effect.Deep.try_with body ()
    { effc = (fun (type a) (eff : a Effect.t) ->
        match eff with
        | Identity n ->
            Some (fun (k : (a, _) Effect.Deep.continuation) ->
              Effect.Deep.continue k n)
        | _ -> None) }
let input_in_range n = 0 <= n && n <= 20
let output_in_range n = 10 <= n && n <= 30
let[@effect_contract Identity (input_in_range |> output_in_range)] checked n =
  Effect.perform (Identity n)
let scenario n =
  try
    let result = handle_identity (fun () -> checked n) in
  with Contract.Blame { party; contract } ->
    Printf.printf "  blame: %s (%s)\n" party contract
let%contract_main () =
  scenario 5;  (* Input passes, output fails. *)
  scenario 10; (* Both pass. *)
  scenario 15; (* Both pass. *)
  scenario 20; (* Both pass. *)
  scenario 25  (* Input fails. *)
```
] <ocaml-example-contract-effect>

Although we do not provide an implementation for Contract-Handlers Contracts, which separates the contract effects and provide scoping through handlers. The contract system implemented can implement the contract capabilities as described by @cameron2024effectful. There is a caveat that states are cleared intentionally, which should be handled nicely under scoped Contract-Handler Contracts. Below, we show how each capabilities are implemented under the OCaml implementation of our contract system with support for Main-Effect Contracts.

#rn("ALLOW CALL") A state is used to mark allowance across function calls.

#rn("EXCEPTIONS") Effects implement exceptions, and Main-Effect Contracts are used to constrains them.

#rn("FRAMING") Mutable boxes are implemented using effects with get/set operations over their box's index, and Main-Effect Contracts are used to control which box is allowed.

#rn("GHOST STATE") State bits are used, and accessible only to contracts.

#rn("MUST CALL") A state bit is used to mark called functions. Function required to call sets this bit.

#rn("NON-REENTRANCE") A state bit is used to mark entrance. Function contract sets this bit in domain contract, and unsets this bit in codomain contract.

#rn("PURE") Assumes that side-effects are modeled as effects, Main-Effect Contracts rejects every possible effects.

#rn("RESTRICTED EFFECTS") Assumes that side-effects are modeled as effects, Main-Effect Contracts rejects some effects.

#rn("TERMINATION") A state is used to track/monitor the input size.

#rn("UNION CONTRACTS") A state is used to track the checking state over higher-order contracts.
