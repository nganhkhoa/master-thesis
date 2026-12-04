open Conteff_lib
let in_range x = (0 <= x) && (x <= 9)
let main () =
  let __conteff_raw_process_2 compute = compute 7 in
  let __conteff_mon_process_1 __conteff_neg3 =
    let __conteff_pred4 = in_range in
    let __conteff_pred5 = Contract.any in
    let __conteff_f6 = __conteff_raw_process_2 in
    fun __conteff_x7 ->
      Conteff_lib.Contract.check ~pos:"Dependent.main.process"
        ~loc:"Dependent.main.process" __conteff_pred5
        (__conteff_f6
           (let __conteff_f8 = __conteff_x7 in
            fun __conteff_x9 ->
              let x =
                Conteff_lib.Contract.check ~pos:"Dependent.main.process"
                  ~loc:"Dependent.main.process" __conteff_pred4 __conteff_x9 in
              let __conteff_pred10 r = r = ("ID" ^ (string_of_int x)) in
              Conteff_lib.Contract.check ~pos:__conteff_neg3
                ~loc:"Dependent.main.process" __conteff_pred10
                (__conteff_f8
                   (Conteff_lib.Contract.check ~pos:"Dependent.main.process"
                      ~loc:"Dependent.main.process" __conteff_pred4
                      __conteff_x9)))) in
  Printf.printf "good: %s\n"
    ((__conteff_mon_process_1 "Dependent.main")
       (fun x -> "ID" ^ (string_of_int x)));
  (let _ =
     (__conteff_mon_process_1 "Dependent.main")
       (fun x -> "[" ^ ((string_of_int x) ^ "]")) in
   ())
let () = Conteff_lib.Contract.run_deep (fun () -> main ())
