open Conteff_lib
let positive x = x > 0

let%contract_main () =
  let[@contract dep_args [(x, positive)] (fun x -> fun r -> r = x + 1)]
      successor x = x + 1 in
  Printf.printf "successor 5 = %d\n" (successor 5);
  try
    ignore (successor 0);
    failwith "expected blame"
  with Contract.Blame _ -> Printf.printf "successor 0: bad argument rejected\n"
