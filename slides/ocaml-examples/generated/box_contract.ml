open Conteff_lib
let is_pos x = x > 0
let main () =
  let __conteff_raw_b_2 = Box.create 1 in
  let __conteff_mon_b_1 __conteff_neg3 =
    let __conteff_pred4 = is_pos in
    let __conteff_box5 = __conteff_raw_b_2 in
    Conteff_lib.Box.make
      ~get:(fun () ->
              Conteff_lib.Contract.check ~pos:"Box_contract.main.b"
                ~loc:"Box_contract.main.b" __conteff_pred4
                (Conteff_lib.Box.get __conteff_box5))
      ~set:(fun __conteff_v6 ->
              Conteff_lib.Box.set __conteff_box5
                (Conteff_lib.Contract.check ~pos:__conteff_neg3
                   ~loc:"Box_contract.main.b" __conteff_pred4 __conteff_v6)) in
  Box.set (__conteff_mon_b_1 "Box_contract.main") (-1)
let () = Conteff_lib.Contract.run_deep (fun () -> main ())
