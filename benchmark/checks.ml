let positive x = x > 0
let check predicate x =
  Contract.check ~pos:"benchmark" ~loc:"positive" predicate x

let flat () =
  ignore (check positive 1)

let nested () =
  let outer x =
    ignore (check positive x);
    positive x
  in
  ignore (check outer 1)

let time run program iterations =
  let start = Unix.gettimeofday () in
  for _ = 1 to iterations do run program done;
  (Unix.gettimeofday () -. start) *. 1000.

let () =
  Printf.printf "program,iterations,total_checks,shallow_ms,deep_ms\n%!";
  List.iter (fun (name, program, checks) ->
    List.iter (fun iterations ->
      let shallow = time Contract.run program iterations in
      let deep = time Contract.run_deep program iterations in
      Printf.printf "%s,%d,%d,%.6f,%.6f\n%!"
        name iterations (iterations * checks) shallow deep
    ) [1; 10; 100; 1_000; 10_000; 100_000; 1_000_000; 10_000_000]
  ) ["flat", flat, 1; "nested", nested, 2]
