open Conteff_lib
let is_pos x = x > 0
let is_neg x = x < 0

let expect_blame name f =
  try
    f ();
    failwith (name ^ ": expected blame")
  with Contract.Blame _ -> Printf.printf "%s: rejected\n" name

let%contract_main () =
  let[@contract ((Contract.any @-> is_neg), is_neg)] pair =
    (fun () -> 1), -1 in
  let f, _ = pair in
  expect_blame "tuple function result" (fun () -> ignore (f ()));
  let[@contract box is_pos] b = Box.create 1 in
  expect_blame "box write" (fun () -> Box.set b (-1));
  let[@contract vector is_pos] v = Vector.create 3 1 in
  expect_blame "vector write" (fun () -> Vector.set v 2 (-4))
