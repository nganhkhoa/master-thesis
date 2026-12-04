let positive x = x > 0
let main () =
  let __conteff_raw_a_2 = 5 in
  let __conteff_mon_a_1 __conteff_neg3 =
    let __conteff_pred4 = positive in
    Conteff_lib.Contract.check ~pos:"Flat.main.a" ~loc:"Flat.main.a"
      __conteff_pred4 __conteff_raw_a_2 in
  let __conteff_raw_b_6 = 8 in
  let __conteff_mon_b_5 __conteff_neg7 =
    let __conteff_pred8 x = (x mod 2) = 0 in
    Conteff_lib.Contract.check ~pos:"Flat.main.b" ~loc:"Flat.main.b"
      __conteff_pred8 __conteff_raw_b_6 in
  Printf.printf "accepted: %d, %d\n" (__conteff_mon_a_1 "Flat.main")
    (__conteff_mon_b_5 "Flat.main");
  (let __conteff_raw_invalid_10 = (-1) in
   let __conteff_mon_invalid_9 __conteff_neg11 =
     let __conteff_pred12 = positive in
     Conteff_lib.Contract.check ~pos:"Flat.main.invalid"
       ~loc:"Flat.main.invalid" __conteff_pred12 __conteff_raw_invalid_10 in
   let _ = __conteff_mon_invalid_9 "Flat.main" in ())
let () = Conteff_lib.Contract.run_deep (fun () -> main ())
