(* formula ::= formula '&' formula | formula '|' formula | '!' formula | '(' formula ')' | atom
atom    ::= expr '<' expr | expr '=' expr | 'true' | 'false'
expr    ::= expr '+' expr | expr '*' expr | number | '(' expr ')'
 *)


type token =  
| TOR_FORM
| TTRUE
| TFALSE
| TBANG
| TLPAREN
| TRPAREN
| TNUM of int
| TPLUS
| TSTAR
| TLT | TEQ
| TAND_FORM
| TEOF

type expr =
| For_and of expr * expr
| For_or of expr * expr
| For_not of expr 
| Atom_lt of expr * expr | Atom_eq of expr * expr
| Atom_true
| Atom_false
| Expr_add of expr * expr
| Expr_mul of expr * expr
| Expr_num of int
let tokens = ref []

(* formula level: | binds loosest, then &, then !, then atom/parens *)
let parse tokens = 
  let peek () = match !tokens with 
    | t :: _ -> t
    | [] -> TEOF
  in 
  let advance () = match !tokens with 
    | _ :: tl -> tokens := tl
    | [] -> () 
  in
  (* expect the next token to be t: if this happens, then advance*)
  let expect t =
    if peek () = t then advance ()
    else failwith "parse error: unexpected token"
  in

  let rec parse_formula () =
    let lhs = ref (parse_and_formula ()) in
    while peek () = TOR_FORM do
      advance (); let rhs = parse_and_formula () in
      lhs := For_or (!lhs, rhs)
    done; !lhs

  and parse_and_formula () =
    let lhs = ref (parse_not_formula ()) in
    while peek () = TAND_FORM do
      advance (); let rhs = parse_not_formula () in
      lhs := For_and (!lhs, rhs)
    done; !lhs

  and parse_not_formula () =
    match peek () with
    | TBANG -> advance (); For_not (parse_not_formula ())
    | _ -> parse_formula_atom ()

  and parse_formula_atom () =
    match peek () with
    | TLPAREN -> advance (); let f = parse_formula () in expect TRPAREN; f
    | _ -> parse_atom ()          (* <-- hands off to the ATOM category *)

  (* atom level: parses an expr, then a relational operator, then another expr *)
  and parse_atom () =
    match peek () with
    | TTRUE -> advance (); Atom_true
    | TFALSE -> advance (); Atom_false
    | _ ->
      let lhs = parse_expr () in      (* <-- hands off to the TERM/EXPR category *)
      (match peek () with
      | TLT -> advance (); let rhs = parse_expr () in Atom_lt (lhs, rhs)
      | TEQ -> advance (); let rhs = parse_expr () in Atom_eq (lhs, rhs)
      | _ -> failwith "expected relation")

  (* expr level: its own precedence climbing, same pattern as before *)
  and parse_expr () =
    let lhs = ref (parse_term ()) in
    while peek () = TPLUS do
      advance (); let rhs = parse_term () in lhs := Expr_add (!lhs, rhs)
    done; !lhs

  and parse_term () =
    let lhs = ref (parse_expr_atom ()) in
    while peek () = TSTAR do
      advance (); let rhs = parse_expr_atom () in lhs := Expr_mul (!lhs, rhs)
    done; !lhs

  and parse_expr_atom () =
    match peek () with
    | TNUM n -> advance (); Expr_num n
    | TLPAREN -> advance (); let e = parse_expr () in expect TRPAREN; e
    | _ -> failwith "expected expr atom"
  in
  parse_formula () 
