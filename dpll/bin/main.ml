open Format

module Lit = struct 
  type t = int
  let compare = compare
end

module LitSet = Set.Make(Lit)
module ClauseSet = Set.Make(LitSet)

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


let parse_formula s = 
  let n = String.length s in 
  let pos = ref 0 in 
  let skip_ws () = (*whitespace*)
    while !pos < n && begin match s.[!pos] with ' ' | '\n' | '\r' | '\t' -> true | _ -> false end do
      incr pos
    done
  in
  let peek () = skip_ws (); if !pos < n then Some s.[!pos] else None in
  let expect c = 
    skip_ws ();
    if !pos < n && s.[!pos] = c then incr pos
    else failwith (Printf.sprintf "expectd '%c' at pos %d, got: %s" c !pos (if !pos < n then String.make 1 s.[!pos] else "EOF"))
  in
  let parse_int () = (*could be negative too*)
    skip_ws ();
    let start = !pos in 
    if !pos < n && s.[!pos] = '-' then incr pos;
    while !pos < n && begin match s.[!pos] with '0'..'9' -> true | _ -> false end do 
      incr pos 
    done;
    let problematic = (String.sub s start (!pos -start)) in
    try int_of_string problematic
    with Failure _ -> failwith (Printf.sprintf "bad int %s at position %d" problematic start)
  in
  let parse_lit_list () = 
    expect '[';
    let lits = ref [] in
    begin match peek () with 
    | Some ']' -> ()
    | _ -> 
      lits := [parse_int ()];
      while peek () = Some ',' do
        expect ',';
        lits := parse_int () :: !lits
      done
    end;
    expect ']'; 
    clause (List.rev !lits)
  in
  let clauses = ref [] in
  (*the main thing*)
  expect '[';
  begin match peek () with 
  | Some ']' -> ()
  | _ -> 
    clauses := [parse_lit_list ()];
    while peek () = Some ',' do
      expect ',';
      clauses := parse_lit_list () :: !clauses
    done
  end;
  expect ']'; (*but i thought these were the problem?*)
  formula (List.rev !clauses)


let run test = 
  let fmt_stdout = Format.std_formatter in
  let fmt_stderr = Format.err_formatter in
  begin
    match solve test with
    | Some assign -> 
      let assign = List.sort_uniq (fun a b -> compare (abs a) (abs b)) assign in 
      let substrs = List.map (fun lit -> Printf.sprintf "x%d = %d" (abs lit) (if lit > 0 then 1 else 0)) (assign) in
      Format.fprintf fmt_stdout "SAT\n"; 
      let vars_to_print = String.concat ", " substrs in
      (Format.fprintf fmt_stderr "%s\n" vars_to_print)  (*my only question is if dont-care variables should be displayed too*)
    | None -> Format.fprintf fmt_stdout "UNSAT\n" 
  end;
  Format.pp_print_flush fmt_stdout ();
  Format.pp_print_flush fmt_stderr ()

let () = 
  (*is reading one-line the problem? why do i always seem to be the only one struggling with inputs >:(? SERIOUSLY! *)
  let _read_all () = 
    let buf = Buffer.create 1024 in
    (try
      while true do 
        Buffer.add_string buf (input_line stdin);
        Buffer.add_char buf '\n'
      done
    with End_of_file -> ());
    Buffer.contents buf (*i feel like this isnt even going to work.. or might get stuck depending on how the platform tests it*)
  in
  let input = parse_formula (read_line ()) in
  run input
