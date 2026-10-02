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

(*`i dont know where to leave stuff yet ------------------------------------------------- *)

(*1- ast*)
type expr =
| Const of int
| Var of string
| Assgn of string * expr
| Neg of expr
| Add of expr * expr
| Sub of expr * expr
| Div of expr * expr
| Shl of expr * expr
| Shr of expr * expr 
| And of expr * expr
| Or of expr * expr
| Xor of expr * expr

(*2- tokens and tokenizer*)
type token =
| TINT of int
| TIDENT of string
| TASSGN of string * token
| TNOT | TAND | TOR | TXOR
| TPLUS | TMINUS | TSTAR  | TSLASH 
| TSHR | TSHL 
| TLPAREN | TRPAREN
| TEOF

let tokenize s = 
  let n = String.length s in 
  let pos = ref 0 in 
  let tokens = ref [] in
  let is_digit c = c >= '0' && c <= '9' in
  let is_alpha c = (c >= 'a' && c <= z) || (c >= 'A' && c <= 'Z') in
  let is_alphanumeric c = is_alpha c || is_digit c in
  while !pos <= n do
    (*1 - get current char*)
    let c = s.[!pos] in

    (*2 - map to token *)
    begin match c with 
    | ' ' | '\t' | '\n' | '\r' -> ()
    | '+' -> tokens := TPLUS :: !tokens
    | '-' -> tokens := TMINUS :: !tokens
    | '*' -> tokens := TSTAR :: !tokens
    | '/' -> tokens := TSLASH :: !tokens
    | '~' -> tokens := TNOT :: !tokens
    | '|' -> tokens := TOR :: !tokens
    | '^' -> tokens := TXOR :: !tokens
    | '(' -> tokens := TLPAREN :: !tokens
    | ')' -> tokens := TRPAREN :: !tokens
    | '&' -> tokens := TAND :: !tokens
    | '>' when !pos + 1 < n && s.[!pos+1] = '>' -> tokens := TSHR :: !tokens; incr pos
    | '<' when !pos + 1 < n && s.[!pos+1] = '<' -> tokens := TSHL :: !tokens; incr pos
    | c when is_alpha c -> 
      (*alpha char: *)
      let start = !pos in
      while !pos < n && is_alphanumeric s.[!pos] do
        incr pos
      done;
      tokens := TIDENT (String.sub s start (!pos-start)) :: !tokens;
      decr pos;
    | c when is_digit c ->
      (*digit*)
      let start = !pos in
      while !pos < n && is_digit s.[!pos] do
        incr pos
      done;
      tokens := TINT (int_of_string (String.sub s start (!pos-start))) :: !tokens;
      decr pos
    | c -> failwith (Printf.sprintf "unexpected char '%c' at pos %d" c !pos)
    end;
    (*3 - increment position *)
    incr pos;
    done;
    List.rev (TEOF :: !tokens)


(*
 * 1. Bit-blasting: Convert bit-vector expressions into Boolean expressions, introducing one Boolean variable for each bit.
 * 2. SAT solving: Convert the Boolean expression into CNF and solve it using DPLL.
*)


(* let skip_ws () = (*whitespace*)
    while !pos < n && begin match s.[!pos] with ' ' | '\t' | '\n' | '\r' -> true | _ -> false end do
      incr pos
    done
  in
  let peek () = skip_ws (); if !pos < n then Some s.[!pos] else None in
  let expect c = 
    skip_ws ();
    if !pos < n && s.[!pos] = c then incr pos
    else failwith (Printf.sprintf "expectd '%c' at pos %d" c !pos)
  in
  let parse_int () = (*could be negative too*)
    skip_ws ();
    let start = !pos in 
    if !pos < n && s.[!pos] = '-' then incr pos;
    while !pos < n && begin match s.[!pos] with '0'..'9' -> true | _ -> false end do 
      incr pos 
    done;
    int_of_string (String.sub s start (!pos -start))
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
  expect ']'; 
  formula
   (List.rev !clauses) *)


let t1 = formula [clause [1; 2]; clause [2; -3; 4]; clause [-1; -2]; clause [-1; -3; -4;]; clause [1]]
let t2 = formula [clause [1; 2]; clause [-1; 2]; clause [-2; -3]; clause [-2; 3]]
let run test = 
  let fmt_stdout = Format.std_formatter in
  let fmt_stderr = Format.err_formatter in
  begin
    match solve test with
    | Some assign -> 
      let assign = List.sort_uniq (fun a b -> compare (abs a) (abs b)) assign in 
      let substrs = List.map (fun lit -> Printf.sprintf "x%d = %d" (abs lit) (if lit > 0 then 1 else 0)) (assign) in
      Format.fprintf fmt_stdout "SAT: "; 
      let vars_to_print = String.concat ", " substrs in
      (Format.fprintf fmt_stderr "%s\n" vars_to_print)  (*my only question is if dont-care variables should be displayed too*)
    | None -> Format.fprintf fmt_stdout "UNSAT\n" 
  end;
  Format.pp_print_flush fmt_stdout ();
  Format.pp_print_flush fmt_stderr ()

let () = 
  let input = parse_formula Sys.argv.(1) in
  run input
