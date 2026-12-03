open Conteff_lib
let positive x = x > 0

let%contract_main () =
  let[@contract positive @-> positive] identity x = x in
  Printf.printf "identity 5 = %d\n" (identity 5);
  try
    ignore (identity 0);
    failwith "expected blame"
  with Contract.Blame _ -> Printf.printf "identity 0: bad argument rejected\n"
