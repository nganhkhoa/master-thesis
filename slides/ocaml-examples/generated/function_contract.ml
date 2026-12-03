open Conteff_lib
let positive x = x > 0
let () =
  Conteff_lib.Contract.run_deep
    (fun () ->
       let __conteff_raw_identity_2 x = x in
       let __conteff_mon_identity_1 __conteff_neg3 =
         let __conteff_pred4 = positive in
         let __conteff_pred5 = positive in
         let __conteff_f6 = __conteff_raw_identity_2 in
         fun __conteff_x7 ->
           Conteff_lib.Contract.check ~pos:"Function_contract.identity"
             ~loc:"Function_contract.identity" __conteff_pred5
             (__conteff_f6
                (Conteff_lib.Contract.check ~pos:__conteff_neg3
                   ~loc:"Function_contract.identity" __conteff_pred4
                   __conteff_x7)) in
       Printf.printf "identity 5 = %d\n"
         ((__conteff_mon_identity_1 "Function_contract") 5);
       (try
          ignore ((__conteff_mon_identity_1 "Function_contract") 0);
          failwith "expected blame"
        with
        | Contract.Blame _ ->
            Printf.printf "identity 0: bad argument rejected\n"))
