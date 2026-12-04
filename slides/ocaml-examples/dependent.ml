open Conteff_lib
let in_range x = 0 <= x && x <= 9
let main () =
  let[@contract (dep in_range (fun x -> fun r ->
      r = "ID" ^ string_of_int x)) @-> Contract.any]
      process compute = compute 7 in
  Printf.printf "good: %s\n"
    (process (fun x -> "ID" ^ string_of_int x));
  (* blames Dependent.main *)
  let _ = process (fun x -> "[" ^ string_of_int x ^ "]") in
  ()

let%contract_main () = main ()
