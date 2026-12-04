open Conteff_lib
let in_range x = (0 <= x) && (x <= 9)
let length_three s = (String.length s) = 3
let main () =
  let __conteff_raw_process_2 compute = compute 7 in
  let __conteff_mon_process_1 __conteff_neg3 =
    let __conteff_pred4 = in_range in
    let __conteff_pred5 = length_three in
    let __conteff_pred6 = Contract.any in
    let __conteff_f7 = __conteff_raw_process_2 in
    fun __conteff_x8 ->
      Conteff_lib.Contract.check ~pos:"Function_contract.main.process"
        ~loc:"Function_contract.main.process" __conteff_pred6
        (__conteff_f7
           (let __conteff_f9 = __conteff_x8 in
            fun __conteff_x10 ->
              Conteff_lib.Contract.check ~pos:__conteff_neg3
                ~loc:"Function_contract.main.process" __conteff_pred5
                (__conteff_f9
                   (Conteff_lib.Contract.check
                      ~pos:"Function_contract.main.process"
                      ~loc:"Function_contract.main.process" __conteff_pred4
                      __conteff_x10)))) in
  Printf.printf "good: %s\n"
    ((__conteff_mon_process_1 "Function_contract.main")
       (fun x -> "ID" ^ (string_of_int x)));
  (let _ =
     (__conteff_mon_process_1 "Function_contract.main")
       (fun x -> "wrong" ^ (string_of_int x)) in
   ())
let () = Conteff_lib.Contract.run_deep (fun () -> main ())
