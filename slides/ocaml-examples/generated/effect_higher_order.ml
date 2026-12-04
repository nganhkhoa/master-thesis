open Conteff_lib
type _ Effect.t +=  
  | Exchange: ((int -> int) * int) -> (int -> int) Effect.t 
let positive n = n > 0
let even n = (n mod 2) = 0
let __conteff_raw_main_2 (provided_result, input, output_input) =
  let provided _ = provided_result in
  let output_func = Effect.perform (Exchange (provided, input)) in
  output_func output_input
let __conteff_mon_main_1 __conteff_neg3 =
  let __conteff_pred4 = positive in
  let __conteff_pred5 = even in
  let __conteff_pred6 = Contract.any in
  let __conteff_pred7 = positive in
  let __conteff_pred8 = even in
  let __conteff_intercept9 : type a. a Effect.t -> (unit -> a) option =
    function
    | Exchange __conteff_payload10 ->
        Some
          ((fun () ->
              let __conteff_checked_request11 =
                let (__conteff_v13, __conteff_v14) = __conteff_payload10 in
                let __conteff_r15 =
                  let __conteff_f17 = __conteff_v13 in
                  fun __conteff_x18 ->
                    Conteff_lib.Contract.check
                      ~pos:"Effect_higher_order.main"
                      ~loc:"Effect_higher_order.main" __conteff_pred5
                      (__conteff_f17
                         (Conteff_lib.Contract.check ~pos:__conteff_neg3
                            ~loc:"Effect_higher_order.main" __conteff_pred4
                            __conteff_x18)) in
                let __conteff_r16 =
                  Conteff_lib.Contract.check ~pos:"Effect_higher_order.main"
                    ~loc:"Effect_higher_order.main" __conteff_pred6
                    __conteff_v14 in
                (__conteff_r15, __conteff_r16) in
              let __conteff_effect_result12 =
                Effect.perform (Exchange __conteff_checked_request11) in
              let __conteff_f19 = __conteff_effect_result12 in
              fun __conteff_x20 ->
                Conteff_lib.Contract.check ~pos:__conteff_neg3
                  ~loc:"Effect_higher_order.main" __conteff_pred8
                  (__conteff_f19
                     (Conteff_lib.Contract.check
                        ~pos:"Effect_higher_order.main"
                        ~loc:"Effect_higher_order.main" __conteff_pred7
                        __conteff_x20))))
    | _ -> None in
  Conteff_lib.Contract.effectful_function
    { Conteff_lib.Contract.intercept = __conteff_intercept9 }
    __conteff_raw_main_2
let main __conteff_a21 = __conteff_mon_main_1 "external" __conteff_a21
  [@@warning "-32"]
let run1 () = (__conteff_mon_main_1 "Effect_higher_order.run1") (3, 1, 1)
let run2 () = (__conteff_mon_main_1 "Effect_higher_order.run2") (2, 1, 1)
let run3 () = (__conteff_mon_main_1 "Effect_higher_order.run3") (2, 0, 1)
let run4 () = (__conteff_mon_main_1 "Effect_higher_order.run4") (2, 1, 0)
let handle_exchange body =
  let output_func _ = 3 in
  Effect.Deep.try_with body ()
    {
      effc =
        (fun (type a) (eff : a Effect.t) ->
           match eff with
           | Exchange (provided, input) ->
               Some
                 ((fun (k : (a, _) Effect.Deep.continuation) ->
                     let _ = provided input in
                     Effect.Deep.continue k output_func))
           | _ -> None)
    }
let () =
  Conteff_lib.Contract.run_deep
    (fun () ->
       let scenario =
         if (Array.length Sys.argv) > 1 then Sys.argv.(1) else "run2" in
       let _ =
         handle_exchange
           (fun () ->
              match scenario with
              | "run1" -> run1 ()
              | "run2" -> run2 ()
              | "run3" -> run3 ()
              | "run4" -> run4 ()
              | _ -> invalid_arg "unknown scenario") in
       ())
