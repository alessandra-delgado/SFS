module Lit = struct 
  type t = int
  let compare = compare
end

module LitSet = Set.Make(Lit)
module ClauseSet = Set.Make(LitSet)

type clause = LitSet.t
type formula = ClauseSet.t

let simplify_formula formula lit =
  let ignore_sat = ClauseSet.filter (fun c -> not (LitSet.mem lit c)) formula in
  let remove_lit = ClauseSet.map (fun c -> LitSet.remove (-lit) c) ignore_sat in
  remove_lit
  
let find_unit formula = 
  ClauseSet.fold (fun c acc -> 
    match acc with
    | Some _ -> acc
    | None -> if LitSet.cardinal c = 1 then Some c else None)
  formula None

let rec propagate_unit formula assignments = 
  match find_unit formula with
  | Some c ->
    let lit = LitSet.choose c in 
    propagate_unit (simplify_formula formula lit) (lit :: assignments)
  | None -> (formula, assignments) (*no more unit clauses*)

  let eliminate_pure formula assignments =
    let all_literals formula = 
      ClauseSet.fold (fun c acc -> LitSet.union c acc) formula LitSet.empty
    in
    let pure_literals formula =
      let all = all_literals formula in
      LitSet.filter (fun l -> not (LitSet.mem (-l) all)) all
    in
  let pures = pure_literals formula in
  LitSet.fold (fun lit (f, assign) -> (simplify_formula f lit, lit :: assign)) pures (formula, assignments)

let choose_literal formula = LitSet.choose (ClauseSet.choose formula)

let rec dpll formula assignments =
  let f, assign = propagate_unit formula assignments in
  let f, assign = eliminate_pure f assign in 
  if ClauseSet.is_empty f then Some assign
  else if ClauseSet.exists LitSet.is_empty f then None
  else let lit = choose_literal f in
  match dpll (simplify_formula f lit) (lit :: assign) with
  | Some result -> Some result
  | None -> dpll (simplify_formula f (-lit)) (-lit :: assign)

let solve f = dpll f []

let clause lits = LitSet.of_list lits
let formula clauses = ClauseSet.of_list clauses

let t1 = formula [clause [1; 2]; clause [2; -3; 4]; clause [-1; -2]; clause [-1; -3; -4;]; clause [1]]
let t2 = formula [clause [1; 2]; clause [-1; 2]; clause [-2; -3]; clause [-2; 3]]
let run lbl test = 
  Printf.printf "%s: " lbl;
  match solve test with
  | Some assign -> List.iter (Printf.printf "%d ") (List.rev assign); print_newline ()
  | None -> print_endline "UNSAT"

let () = 
  run "teste 1" t1;
  run "teste 2" t2
    