open Conteff_lib
let positive x = x > 0
let () =
  Conteff_lib.Contract.run_deep
    (fun () ->
       let __conteff_raw_successor_2 x = x + 1 in
       let __conteff_mon_successor_1 __conteff_neg3 =
         let __conteff_pred4 = positive in
         let __conteff_f5 = __conteff_raw_successor_2 in
         fun __conteff_x6 ->
           let x =
             Conteff_lib.Contract.check ~pos:__conteff_neg3
               ~loc:"Dependent_args.successor" __conteff_pred4 __conteff_x6 in
           let __conteff_pred7 r = r = (x + 1) in
           Conteff_lib.Contract.check ~pos:"Dependent_args.successor"
             ~loc:"Dependent_args.successor" __conteff_pred7
             (__conteff_f5
                (Conteff_lib.Contract.check ~pos:__conteff_neg3
                   ~loc:"Dependent_args.successor" __conteff_pred4
                   __conteff_x6)) in
       Printf.printf "successor 5 = %d\n"
         ((__conteff_mon_successor_1 "Dependent_args") 5);
       (try
          ignore ((__conteff_mon_successor_1 "Dependent_args") 0);
          failwith "expected blame"
        with
        | Contract.Blame _ ->
            Printf.printf "successor 0: bad argument rejected\n"))
