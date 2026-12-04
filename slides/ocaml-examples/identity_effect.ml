type _ Effect.t += Identity : int -> int Effect.t

let input_in_range n = 0 <= n && n <= 20
let output_in_range n = 10 <= n && n <= 30

(* Requests must be in [0, 20], responses in [10, 30]. *)
let[@effect_contract Identity (input_in_range |> output_in_range)] checked n =
  Effect.perform (Identity n)

let handle_identity body =
  Effect.Deep.try_with body ()
    { effc = (fun (type a) (eff : a Effect.t) ->
        match eff with
        | Identity n ->
            Some (fun (k : (a, _) Effect.Deep.continuation) ->
              Effect.Deep.continue k n)
        | _ -> None) }

let main () =
  Printf.printf "good: %d\n%!" (handle_identity (fun () -> checked 15));
  (* The request 5 is valid, but the handler's response 5 is not.
     Blames Identity_effect.main (contract Identity_effect.checked). *)
  let _ = handle_identity (fun () -> checked 5) in
  ()

let%contract_main () = main ()
