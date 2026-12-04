open Conteff_lib
let is_pos x = x > 0

let main () =
  let[@contract vector is_pos] v = Vector.create 3 1 in
  Vector.set v 2 (-4)  (* blames Vector_contract.main *)

let%contract_main () = main ()
