open Conteff_lib
let is_pos x = x > 0

let main () =
  let[@contract box is_pos] b = Box.create 1 in
  Box.set b (-1)  (* blames Box_contract.main *)

let%contract_main () = main ()
