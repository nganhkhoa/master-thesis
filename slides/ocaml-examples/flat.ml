open Conteff_lib
let positive x = x > 0

let%contract_main () =
  let[@contract positive] a = 5 in
  let[@contract (fun x -> x mod 2 = 0)] b = 8 in
  Printf.printf "identifier: %d; inline predicate: %d\n" a b;
  try
    let[@contract positive] invalid = -1 in
    Printf.printf "unexpectedly accepted: %d\n" invalid;
    failwith "expected blame"
  with Contract.Blame _ -> Printf.printf "negative value rejected\n"
