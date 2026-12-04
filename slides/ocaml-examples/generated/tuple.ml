open Conteff_lib
let is_neg x = x < 0
let main () =
  let __conteff_raw_pair_2 = ((fun () -> 1), (-1)) in
  let __conteff_mon_pair_1 __conteff_neg3 =
    let __conteff_pred4 = Contract.any in
    let __conteff_pred5 = is_neg in
    let __conteff_pred6 = is_neg in
    let (__conteff_v7, __conteff_v8) = __conteff_raw_pair_2 in
    let __conteff_r9 =
      let __conteff_f11 = __conteff_v7 in
      fun __conteff_x12 ->
        Conteff_lib.Contract.check ~pos:"Tuple.main.pair"
          ~loc:"Tuple.main.pair" __conteff_pred5
          (__conteff_f11
             (Conteff_lib.Contract.check ~pos:__conteff_neg3
                ~loc:"Tuple.main.pair" __conteff_pred4 __conteff_x12)) in
    let __conteff_r10 =
      Conteff_lib.Contract.check ~pos:"Tuple.main.pair"
        ~loc:"Tuple.main.pair" __conteff_pred6 __conteff_v8 in
    (__conteff_r9, __conteff_r10) in
  let (f, _) = __conteff_mon_pair_1 "Tuple.main" in let _ = f () in ()
let () = Conteff_lib.Contract.run_deep (fun () -> main ())
