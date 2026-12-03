open Conteff_lib
let is_pos x = x > 0
let is_neg x = x < 0
let expect_blame name f =
  try f (); failwith (name ^ ": expected blame")
  with | Contract.Blame _ -> Printf.printf "%s: rejected\n" name
let () =
  Conteff_lib.Contract.run_deep
    (fun () ->
       let __conteff_raw_pair_2 = ((fun () -> 1), (-1)) in
       let __conteff_mon_pair_1 __conteff_neg3 =
         let __conteff_pred4 = Contract.any in
         let __conteff_pred5 = is_neg in
         let __conteff_pred6 = is_neg in
         let (__conteff_v7, __conteff_v8) = __conteff_raw_pair_2 in
         let __conteff_r9 =
           let __conteff_f11 = __conteff_v7 in
           fun __conteff_x12 ->
             Conteff_lib.Contract.check ~pos:"Containers.pair"
               ~loc:"Containers.pair" __conteff_pred5
               (__conteff_f11
                  (Conteff_lib.Contract.check ~pos:__conteff_neg3
                     ~loc:"Containers.pair" __conteff_pred4 __conteff_x12)) in
         let __conteff_r10 =
           Conteff_lib.Contract.check ~pos:"Containers.pair"
             ~loc:"Containers.pair" __conteff_pred6 __conteff_v8 in
         (__conteff_r9, __conteff_r10) in
       let (f, _) = __conteff_mon_pair_1 "Containers" in
       expect_blame "tuple function result" (fun () -> ignore (f ()));
       (let __conteff_raw_b_14 = Box.create 1 in
        let __conteff_mon_b_13 __conteff_neg15 =
          let __conteff_pred16 = is_pos in
          let __conteff_box17 = __conteff_raw_b_14 in
          Conteff_lib.Box.make
            ~get:(fun () ->
                    Conteff_lib.Contract.check ~pos:"Containers.b"
                      ~loc:"Containers.b" __conteff_pred16
                      (Conteff_lib.Box.get __conteff_box17))
            ~set:(fun __conteff_v18 ->
                    Conteff_lib.Box.set __conteff_box17
                      (Conteff_lib.Contract.check ~pos:__conteff_neg15
                         ~loc:"Containers.b" __conteff_pred16 __conteff_v18)) in
        expect_blame "box write"
          (fun () -> Box.set (__conteff_mon_b_13 "Containers") (-1));
        (let __conteff_raw_v_20 = Vector.create 3 1 in
         let __conteff_mon_v_19 __conteff_neg21 =
           let __conteff_pred22 = is_pos in
           let __conteff_vec23 = __conteff_raw_v_20 in
           Conteff_lib.Vector.make
             ~length:(Conteff_lib.Vector.length __conteff_vec23)
             ~get:(fun __conteff_i24 ->
                     Conteff_lib.Contract.check ~pos:"Containers.v"
                       ~loc:"Containers.v" __conteff_pred22
                       (Conteff_lib.Vector.get __conteff_vec23 __conteff_i24))
             ~set:(fun __conteff_i24 __conteff_v25 ->
                     Conteff_lib.Vector.set __conteff_vec23 __conteff_i24
                       (Conteff_lib.Contract.check ~pos:__conteff_neg21
                          ~loc:"Containers.v" __conteff_pred22 __conteff_v25)) in
         expect_blame "vector write"
           (fun () -> Vector.set (__conteff_mon_v_19 "Containers") 2 (-4)))))
