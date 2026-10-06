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

(*`i dont know where to leave the new stuff yet ------------------------------------------------- *)

(*1- bit vector ast*)
type expr =
| Const of int
| Var   of string
| Neg   of expr
| Add   of expr * expr
| Sub   of expr * expr
| Div   of expr * expr
| Shl   of expr * expr
| Shr   of expr * expr 
| And   of expr * expr
| Or    of expr * expr
| Xor   of expr * expr

(* top level contraint things *)
type cmp = CEq | CLt | CGt
type constr = {lhs: expr; op: cmp; rhs: expr}

(*environment for the variables  (NAME * VECTOR SIZE) *)
type env = (string * int) list 

(*2- tokens and tokenizer*)
type token =
| TINT of int
| TIDENT of string
| TNOT | TAND | TOR | TXOR
| TPLUS | TMINUS | TSTAR  | TSLASH 
| TEQ | TLT |TGT
| TSHR | TSHL 
| TLPAREN | TRPAREN
| TEOF

let tokenize s = 
  let n = String.length s in 
  let pos = ref 0 in 
  let tokens = ref [] in
  let is_digit c = c >= '0' && c <= '9' in
  let is_alpha c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') in
  let is_alphanumeric c = is_alpha c || is_digit c in
  while !pos < n do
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
    | '=' -> tokens := TEQ :: !tokens
    | '(' -> tokens := TLPAREN :: !tokens
    | ')' -> tokens := TRPAREN :: !tokens
    | '&' -> tokens := TAND :: !tokens
    | '>' when !pos + 1 < n && s.[!pos+1] = '>' -> tokens := TSHR :: !tokens; incr pos
    | '>' -> tokens := TGT :: !tokens
    | '<' when !pos + 1 < n && s.[!pos+1] = '<' -> tokens := TSHL :: !tokens; incr pos
    | '<' -> tokens := TLT :: !tokens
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

let parse_bit_vector_expr tokens =
  (* peek the next token, returns that same token*) 
  let peek () = match !tokens with 
    | t :: _ -> t
    | [] -> TEOF
  in 
  (* remove head token, return rest *)
  let advance () = match !tokens with 
    | _ :: tl -> tokens := tl
    | [] -> () 
  in
  (* expect the next token to be t: if this happens, then advance*)
  let expect t =
    if peek () = t then advance ()
    else failwith "parse error: unexpected token"
  in

  (*precedence :  | < ^ < & < ~ *)
  (*start point, though this chain could have been done differently..*)
  let rec parse_or () =
    let lhs = ref (parse_xor ()) in
    while peek () = TOR do
      advance (); let rhs = parse_xor () in 
      lhs := Or (!lhs, rhs)
    done;
    !lhs
  and parse_xor () =
    let lhs = ref (parse_and ()) in
    while peek () = TXOR do 
      advance ();
      let rhs = parse_and () in
      lhs := Xor(!lhs, rhs)
    done;
    !lhs
  and parse_and () =
    let lhs = ref (parse_unary ()) in
    while peek () = TAND do
      advance ();
      let rhs = parse_unary () in
      lhs := And(!lhs, rhs)
    done;
    !lhs
  and parse_unary () =
    match peek () with
    | TNOT -> advance (); Neg(parse_unary ())
    | _ -> parse_atom ()
  and parse_atom () = 
    match peek () with 
    | TINT n -> advance (); Const n
    | TIDENT x -> advance (); Var x
    | TLPAREN ->
        advance ();
        let e = parse_or () in
        (*expect there to be a right parenthesis to match the left one after parsing the inside*)
        expect TRPAREN;
        (*though this could have been done with a stack.. i feel that would be more unecessary work though*)
        e
    | _ -> failwith "parse error: expected atom"
  in
  parse_or ()
  
(*now we do the same but for the constrainsts... *)
let parse_constraint tokens = 
  let tokens = ref tokens in
  let peek () = match !tokens with 
    | t :: _ -> t
    | [] -> TEOF
  in
  let advance () = match !tokens with
  | _ :: rest -> tokens := rest
  | [] -> ()
  in
  let lhs = parse_bit_vector_expr tokens in
  let op = match peek () with 
    | TEQ -> advance (); CEq
    | TLT -> advance (); CLt
    | TGT -> advance (); CGt
    | _ -> failwith "expected comparison operator"
  in
  let rhs = parse_bit_vector_expr tokens in
  {lhs; op; rhs}

type bool_formula = 
| BTrue | BFalse
| BAtom of int
| BAnd of bool_formula * bool_formula
| BOr of bool_formula * bool_formula
| BNot of bool_formula

   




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
