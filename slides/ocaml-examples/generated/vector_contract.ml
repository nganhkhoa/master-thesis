open Conteff_lib
let is_pos x = x > 0
let main () =
  let __conteff_raw_v_2 = Vector.create 3 1 in
  let __conteff_mon_v_1 __conteff_neg3 =
    let __conteff_pred4 = is_pos in
    let __conteff_vec5 = __conteff_raw_v_2 in
    Conteff_lib.Vector.make
      ~length:(Conteff_lib.Vector.length __conteff_vec5)
      ~get:(fun __conteff_i6 ->
              Conteff_lib.Contract.check ~pos:"Vector_contract.main.v"
                ~loc:"Vector_contract.main.v" __conteff_pred4
                (Conteff_lib.Vector.get __conteff_vec5 __conteff_i6))
      ~set:(fun __conteff_i6 __conteff_v7 ->
              Conteff_lib.Vector.set __conteff_vec5 __conteff_i6
                (Conteff_lib.Contract.check ~pos:__conteff_neg3
                   ~loc:"Vector_contract.main.v" __conteff_pred4 __conteff_v7)) in
  Vector.set (__conteff_mon_v_1 "Vector_contract.main") 2 (-4)
let () = Conteff_lib.Contract.run_deep (fun () -> main ())
