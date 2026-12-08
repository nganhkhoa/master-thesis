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

= An Extension to the OCaml Implementation <chapter-implementation-extend>

In this chapter, we extend the OCaml contract system described in the previous chapter. The extension includes contracts for boxes and vectors, a contract system supporting contract states, a contract system for disabling contract checking, and contracts for effects. All extensions are added either by providing new attribute(s) and adapting the rewriter, or by providing new abstraction(s) in the library `Conteff_lib`.

== Box and Vector Contracts

The first addition to the current contract system is to provide contracts for boxes or vectors. Usually, the correct way to provide contracts for boxes and vectors is to use chaperones as described by @strickland2012chaperones. A chaperone creates an opaque wrapper over the object, so every get and set operation goes through the chaperone. Chaperones must be implemented as primitive objects in the language. Therefore, OCaml cannot support chaperones. To get around this while delivering contract support for boxes and vectors, `Conteff_lib` provides types for boxes `Box` and vectors `Vector` as OCaml records. A record is a primitive type in OCaml that abstracts multiple items (values or functions or even modules) into a single object. This object has dot notation to obtain or modify a single item.

The provided `Box` and `Vector` are OCaml records of functions, and contracts are attached to the functions. `Box` is a record with two functions `get` and `set` as in @ocaml-box. It is created using `Box.create` with an initial value. Users can use the box through the interface provided by `Conteff_lib`, through `Box.get` and `Box.set`. A box contract can be placed on a box using the attribute `[%mon box contract]`. The rewriter rewrites the expression to unpack the functions, place the contracts onto the functions, and pack them into a box record again. `Vector` is a record with three functions `length,get,set` as in @ocaml-vector and is created by `Vector.create`, using a default value, or `Vector.of_list`, using a list of elements as initial values. The interface provided by `Conteff_lib` includes `Vector.length,Vector.get,Vector.set`. Similarly to box contracts, a vector contract attribute is `[%mon vector contract]`, and the rewriter unpacks, places contracts, and packs again to impose contracts.

Because `Box` and `Vector` are records and not opaque wrappers like chaperones, they have some problems. First, unpacking and packing them eventually loses equality. The same box items `b1` and `b2` lose equality if one of them is imposed with a contract. Secondly, records are not transparent. Records can be opened by users, who can inspect the values inside or replace the functions inside.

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

@ocaml-box-contract shows how a box contract is used. Line 2 creates a box using `Box.create` applied to an initial value. This box is then protected by `[%mon box is_pos]`, so set must be applied with positive numbers, and get must return positive numbers. Line 3 calls `Box.set` with the protected box and a non-positive number. The contract catches and throws a blame.

#figure(caption: [Box Contracts])[
```ocaml
let is_pos n = n > 0 in
let b = [%mon box is_pos] (Box.create 1) in
Box.set b (-1);
```
] <ocaml-box-contract>

@ocaml-vector-contract shows how a vector contract is used. Line 2 creates a vector using `Vector.create` to construct a vector of 3 values with default value `1`. This vector is protected under a contract `[%mon vector is_pos]` that ensures get/set vector elements are positive. Line 3 tries to set the vector's element at index 2 with a negative number. The contract catches and throws a blame.

#figure(caption: [Vector Contracts])[
```ocaml
let is_pos n = n > 0 in
let v = [%mon vector is_pos] (Vector.create 3 1)
Vector.set v 2 (-4))
```
] <ocaml-vector-contract>


== State Contracts

The current contract system can be extended to provide contract states by a global handler controlling states. As previously mentioned in @chapter-effects, effect handlers can encode states using two effects, one for get and one for set; both function handlers return a function accepting the state. OCaml effect handlers can provide states similarly. Under that premise, two new attributes are provided: `%%contract_states` to define contract states as variables, and `%contract_main_states` to add states over `%contract_main`.

States are defined using let bindings, each with the name of the state and its initial value and type. For example, @ocaml-contract-state-declare declares two state variables `a` and `b`. Each state defined is generated with two new effects for get and set, accessible through attributes `%contract_get_*` and `%contract_set_*` respectively, with `*` as the variable name. Following the example, `%contract_get_a` and `%contract_set_a` are attributes to get and set the state variable `a`.

#figure(caption: [OCaml contract state declaration])[
```ocaml
[%%contract_states
let a : bool = false
let b : bool = false ]
```
] <ocaml-contract-state-declare>

Using the `%contract_main_states` attribute at the program entry point function installs a handler with effects for defined states, initialized using the initial values as defined in `%%contract_states`. Limited by the rewriter’s ability, our implementation requires state declaration `%%contract_states` and state installation `%contract_main_states` in the same file.

@ocaml-example-contract-states illustrates a simple example where a state is used to record inputs to the same function. Line 1 defines the contract state `previous` using `[%%contract_states]`. The rewriter takes the state definition and uses it to initialize the states in the handler invocation at line 9 with `%contract_main_states`. Lines 2-7 define the contract code function `nondecreasing`. The contract function gets the state using `[%contract_get_previous]`, then checks it against the contract's input; if the input increases, it sets the state using `[%contract_set_previous]` and returns true; otherwise, it returns false. Line 8 defines a function protected with a function contract having a domain contract as `nondecreasing`, ensuring the input to the function between sequential calls is strictly increasing.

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

Following the work of @cameron2024effectful, we are able to adapt their contracts for effects, Main-Effect Contracts, into our contract system. The attribute to specify a contract for an effect is `[@effect_contract EffectName (domain |> codomain)]`. This attribute states that it captures effect `EffectName`, checks the effect input against the `domain` predicate and checks the effect result with the `codomain` predicate.

An effect contract installs a handler intercepting the effect. Because only the closest handler is responsible for the effect, re-invoking the effect triggers the handler for the same handler installed above. This allows effect intercepting and is the idea to the contracts for effects. Multiple effect contract nesting is supported. The idea is to keep re-invoking the same effect (with its input) until the real effect handler is reached. The order of contract execution is: domain contracts execute from inner to outer, and codomain contracts execute from outer to inner.

The contracts used for effect input and effect output can also be functions, through wrapping with lambdas. Values flowing into the effect are protected under the domain contract, and values flowing out of the effect are protected under the codomain contract.

@ocaml-example-contract-effect illustrates a simple example. Line 1 defines the effect `Identity`, with its handler in lines 2-9. Line 12 defines a function that is protected under a Main-Effect Contract. The effect invocation must satisfy the input contract `input_in_range` and `output_in_range`. These ranges have a misalignment to demonstrate cases of the effect's input failure and effect's output failure.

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

Although our implementation does not provide Contract-Handler Contracts, which separate and scope contract effects using handlers, it can express the contract capabilities described by @cameron2024effectful using contract states and Main-Effect Contracts. One limitation concerns the lifetime of contract state: with a program-wide state handler, a capability may need to reset its state explicitly. Alternatively, `%contract_main_states` can be installed around a chosen function instead of at the program entry point, giving that invocation fresh state. However, this initializes all declared contract states, not just those belonging to the capability. An extension that selectively initializes the relevant states may be possible, but we do not implement it here.

For example, the #rn("MUST CALL") capability requires a program to call a designated callback before returning. In @ocaml-must-call-reset, the callback's domain contract records the call in `has_called`, and the program's range contract checks the state. Installing `%contract_main_states` around each invocation initializes the state to `false` without an explicit reset in the range contract.

#figure(caption: [Fresh state for the MUST CALL capability])[
```ocaml
open Conteff_lib

[%%contract_states let has_called : bool = false]

let record_call _ = [%contract_set_has_called true]; true
let called _ = [%contract_get_has_called]

let[@contract record_call @-> Contract.any] callback x = x + 1
let[@contract Contract.any @-> called] checked_program body =
  body callback

let program body =
  [%contract_main_states] (checked_program body)

let () =
  let _ = program (fun cb -> cb 4) in  (* Passes. *)
  let _ = program (fun _ -> 7) in      (* Blames. *)
  ()
```
] <ocaml-must-call-reset>

// #rn("ALLOW CALL") A state is used to mark allowance across function calls.

// #rn("EXCEPTIONS") Effects implement exceptions, and Main-Effect Contracts are used to constrain them.

// #rn("FRAMING") Mutable boxes are implemented using effects with get/set operations over their box's index, and Main-Effect Contracts are used to control which box is allowed.

// #rn("GHOST STATE") State bits are used, and accessible only to contracts.

// #rn("MUST CALL") A state bit is used to mark called functions. A function required to call sets this bit.

// #rn("NON-REENTRANCE") A state bit is used to mark entrance. A function contract sets this bit in the domain contract, and unsets this bit in the codomain contract.

// #rn("PURE") Assuming that side-effects are modeled as effects, Main-Effect Contracts reject every possible effect.

// #rn("RESTRICTED EFFECTS") Assuming that side-effects are modeled as effects, Main-Effect Contracts reject some effects.

// #rn("TERMINATION") A state is used to track/monitor the input size.

// #rn("UNION CONTRACTS") A state is used to track the checking state over higher-order contracts.
