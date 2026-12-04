open Conteff_lib
let in_range x = 0 <= x && x <= 9
let length_three s = String.length s = 3
let main () =
  let[@contract (in_range @-> length_three) @-> Contract.any]
      process compute = compute 7 in
  Printf.printf "good: %s\n"
    (process (fun x -> "ID" ^ string_of_int x));
  (* blames Function_contract.main *)
  let _ = process (fun x -> "wrong" ^ string_of_int x) in
  ()

let%contract_main () = main ()
