let positive x = x > 0

let main () =
  let[@contract positive] a = 5 in
  let[@contract (fun x -> x mod 2 = 0)] b = 8 in
  Printf.printf "accepted: %d, %d\n" a b;
  let[@contract positive] invalid = -1 in
  let _ = invalid in  (* blames Flat.main.invalid *)
  ()

let%contract_main () = main ()
