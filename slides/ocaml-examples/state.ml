open Conteff_lib
[%%contract_states let previous : int option = None]

let nondecreasing input =
  match [%contract_get_previous] with
  | Some previous when input < previous -> false
  | _ -> [%contract_set_previous (Some input)]; true

let[@contract nondecreasing @-> Contract.any] process input = input * 2

let main () =
  Printf.printf "good: %d\n%!" (process 3);
  let _ = process 2 in  (* blames State.main *)
  ()

let () = [%contract_main_states] (main ())
