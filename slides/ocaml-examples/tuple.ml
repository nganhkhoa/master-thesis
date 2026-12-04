open Conteff_lib
let is_neg x = x < 0

let main () =
  let[@contract ((Contract.any @-> is_neg), is_neg)] pair =
    (fun () -> 1), -1 in
  let f, _ = pair in
  let _ = f () in  (* blames Tuple.main.pair *)
  ()

let%contract_main () = main ()
