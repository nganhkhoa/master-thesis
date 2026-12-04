open Conteff_lib
let in_range x = 0 <= x && x <= 9
let main () =
  let[@contract (dep_args [(x, in_range); (y, fun y -> y > x)]
      (fun x y -> fun r -> r = Printf.sprintf "ID%d%d" x y))
      @-> Contract.any]
      process compute = compute 3 7 in
  Printf.printf "good: %s\n"
    (process (fun x y -> Printf.sprintf "ID%d%d" x y));
  (* blames Dependent_args.main *)
  let _ = process (fun x y -> Printf.sprintf "ID%d%d" y x) in
  ()

let%contract_main () = main ()
