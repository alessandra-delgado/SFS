open Z3
(* https://z3prover.github.io/api/html/ml/Z3 *)

(* grid = [
    [0, 0, 0, 0, 0],
    [4, 0, 0, 0, 2],
    [0, 0, 4, 0, 0],
    [0, 0, 0, 0, 4],
    [0, 0, 0, 0, 0]
]

horizontal_inequalities = [
    ['>', '',  '>', '>'],  
    ['',  '',  '',  ''],   
    ['',  '',  '',  ''],   
    ['',  '',  '',  '<'],  
    ['<', '<', '';  '']    
] *)

type ineq = Lt | Gt | None'
let board = [|
  [|0; 0; 0; 0; 0|];
  [|4; 0; 0; 0; 2|];
  [|0; 0; 4; 0; 0|];
  [|0; 0; 0; 0; 4|];
  [|0; 0; 0; 0; 0|]
|]

let horizontal_inequalities = [|
    [|   Gt;  None';     Gt;   Gt |];
    [|None';  None';  None';  None'|];  
    [|None';  None';  None';  None'|];   
    [|None';  None';  None';     Lt|];  
    [|   Lt;     Lt;  None';  None'|]    
|] 


let () = 
    let ctx = mk_context [] in 
    let solver = Solver.mk_solver ctx None in
    let int_sort = Arithmetic.Integer.mk_sort ctx in

    let cells = Array.init 5 (fun i -> Array.init 5 (fun j -> Expr.mk_const_s ctx (Printf.sprintf "c_%d_%d" i j) int_sort)) in

    let num n = Arithmetic.Integer.mk_numeral_i ctx n in (* create an integer numeral, returns a term with the given value and sort integer.*)

    for i = 0 to 4 do
        for j = 0 to 4 do
            let c = cells.(i).(j) in
            Solver.add solver [Arithmetic.mk_ge ctx c (num 1); Arithmetic.mk_le ctx c (num 5)]
        done;
    done;

    let distinct lst = Solver.add solver [Boolean.mk_distinct ctx lst] in

    for i = 0 to 4 do (*extraction from cells[][] *)
        distinct (Array.to_list cells.(i)); (* distinct numbers for each row*)
        distinct (Array.to_list (Array.init 5 (fun j -> cells.(j).(i)))) (* distinct number for each column *)
    done;

    for i = 0 to 4 do
        for j = 0 to 3 do
            let c = cells.(i).(j) in
            let c' = cells.(i).(j+1) in
            let to_add = match horizontal_inequalities.(i).(j) with 
                | Lt -> Option.some Arithmetic.mk_lt
                | Gt -> Option.some Arithmetic.mk_gt
                | None' -> None
            in
            if Option.is_some to_add then Solver.add solver [Option.get to_add ctx c (c')]
        done
    done;

    for i = 0 to 4 do 
        for j = 0 to 4 do
            if board.(i).(j) <> 0 then 
                Solver.add solver [Boolean.mk_eq ctx cells.(i).(j) (num board.(i).(j))]
        done
    done;

    match Solver.check solver [] with 
    | Solver.SATISFIABLE ->
        let m = Option.get (Solver.get_model solver) in
        for i = 0 to 4 do 
            for j = 0 to 4 do
                begin match Model.eval m cells.(i).(j) true with
                | Some v -> print_string (Expr.to_string v ^ " ")
                | None -> print_string "? "
                end
            done;
            print_newline ()
        done
    | Solver.UNSATISFIABLE -> print_endline "unsat"
    | Solver.UNKNOWN -> print_endline "unknown"
            





