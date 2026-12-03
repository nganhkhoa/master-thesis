open Conteff_lib
type _ Effect.t +=  
  | Conteff_contract_state_previous_Get: int option Effect.t 
  | Conteff_contract_state_previous_Set: int option -> unit Effect.t 
let __conteff_contract_state_previous_get () =
  Effect.perform Conteff_contract_state_previous_Get
let __conteff_contract_state_previous_set value =
  Effect.perform (Conteff_contract_state_previous_Set value)
let __conteff_contract_states_run thunk =
  let __conteff_contract_initial_0 = None in
  let open Effect.Shallow in
    let rec handler : type a.
      unit -> (a, (int option * unit) -> (a * (int option * unit))) handler =
      fun () ->
        {
          retc = (fun value state -> (value, state));
          exnc = (fun e _state -> raise e);
          effc =
            (fun (type b) (eff : b Effect.t) ->
               match eff with
               | Conteff_contract_state_previous_Get ->
                   Some
                     ((fun (k : (b, a) continuation)
                         ((__state0, ()) : (int option * unit)) ->
                         continue_with k __state0 (handler ()) (__state0, ())))
               | Conteff_contract_state_previous_Set next ->
                   Some
                     ((fun (k : (b, a) continuation)
                         ((_, ()) : (int option * unit)) ->
                         continue_with k () (handler ()) (next, ())))
               | _ -> None)
        } in
    fst
      (continue_with (fiber (fun () -> Conteff_lib.Contract.run_deep thunk))
         () (handler ()) (__conteff_contract_initial_0, ()))
let nondecreasing input =
  match __conteff_contract_state_previous_get () with
  | Some previous when input < previous -> false
  | _ -> (__conteff_contract_state_previous_set (Some input); true)
let __conteff_raw_process_2 input = input * 2
let __conteff_mon_process_1 __conteff_neg3 =
  let __conteff_pred4 = nondecreasing in
  let __conteff_pred5 = Contract.any in
  let __conteff_f6 = __conteff_raw_process_2 in
  fun __conteff_x7 ->
    Conteff_lib.Contract.check ~pos:"State.process" ~loc:"State.process"
      __conteff_pred5
      (__conteff_f6
         (Conteff_lib.Contract.check ~pos:__conteff_neg3 ~loc:"State.process"
            __conteff_pred4 __conteff_x7))
let process __conteff_a8 = __conteff_mon_process_1 "external" __conteff_a8
  [@@warning "-32"]
let () =
  __conteff_contract_states_run
    (fun () ->
       List.iter
         (fun input ->
            try
              Printf.printf "%d -> %d\n" input
                ((__conteff_mon_process_1 "State") input)
            with
            | Contract.Blame _ ->
                Printf.printf
                  "%d -> rejected (smaller than previous accepted input)\n"
                  input) [1; 3; 3; 2; 5])
