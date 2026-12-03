open Conteff_lib
let positive x = x > 0
let () =
  Conteff_lib.Contract.run_deep
    (fun () ->
       let __conteff_raw_a_2 = 5 in
       let __conteff_mon_a_1 __conteff_neg3 =
         let __conteff_pred4 = positive in
         Conteff_lib.Contract.check ~pos:"Flat.a" ~loc:"Flat.a"
           __conteff_pred4 __conteff_raw_a_2 in
       let __conteff_raw_b_6 = 8 in
       let __conteff_mon_b_5 __conteff_neg7 =
         let __conteff_pred8 x = (x mod 2) = 0 in
         Conteff_lib.Contract.check ~pos:"Flat.b" ~loc:"Flat.b"
           __conteff_pred8 __conteff_raw_b_6 in
       Printf.printf "identifier: %d; inline predicate: %d\n"
         (__conteff_mon_a_1 "Flat") (__conteff_mon_b_5 "Flat");
       (try
          let __conteff_raw_invalid_10 = (-1) in
          let __conteff_mon_invalid_9 __conteff_neg11 =
            let __conteff_pred12 = positive in
            Conteff_lib.Contract.check ~pos:"Flat.invalid"
              ~loc:"Flat.invalid" __conteff_pred12 __conteff_raw_invalid_10 in
          Printf.printf "unexpectedly accepted: %d\n"
            (__conteff_mon_invalid_9 "Flat");
          failwith "expected blame"
        with | Contract.Blame _ -> Printf.printf "negative value rejected\n"))
