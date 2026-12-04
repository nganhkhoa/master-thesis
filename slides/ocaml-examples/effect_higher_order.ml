open Conteff_lib

type _ Effect.t += Exchange : ((int -> int) * int) -> (int -> int) Effect.t
let positive n = n > 0
let even n = n mod 2 = 0

let[@effect_contract Exchange (((positive @-> even), Contract.any) |> (positive @-> even))]
    main (provided_result, input, output_input) =
  let provided _ = provided_result in
  let output_func = Effect.perform (Exchange (provided, input)) in
  output_func output_input

let run1 () = main (3, 1, 1)
let run2 () = main (2, 1, 1)
let run3 () = main (2, 0, 1)
let run4 () = main (2, 1, 0)

let handle_exchange body =
  let output_func _ = 3 in
  Effect.Deep.try_with body ()
    { effc = (fun (type a) (eff : a Effect.t) ->
        match eff with
        | Exchange (provided, input) ->
            Some (fun (k : (a, _) Effect.Deep.continuation) ->
              let _ = provided input in
              Effect.Deep.continue k output_func)
        | _ -> None) }

let%contract_main () =
  let scenario = if Array.length Sys.argv > 1 then Sys.argv.(1) else "run2" in
  let _ = handle_exchange (fun () -> match scenario with
    | "run1" -> run1 ()
    | "run2" -> run2 ()
    | "run3" -> run3 ()
    | "run4" -> run4 ()
    | _ -> invalid_arg "unknown scenario")
  in ()
