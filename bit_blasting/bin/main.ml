open Format
let width = try int_of_string Sys.argv.(1) with _ -> 16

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

(*
 * 1. Bit-blasting: Convert bit-vector expressions into Boolean expressions, introducing one Boolean variable for each bit.
 * 2. SAT solving: Convert the Boolean expression into CNF and solve it using DPLL.
*)

(*1- bit vector ast*)
type formula =
(* formula: formula ^ formula | formula v formula | ¬formula | (formula) | atom *)
| For_or of formula * formula
| For_and of formula * formula
| For_not of formula
| For_atom of atom
and atom = 
(* atom: term rel term | boolean-identifier -> i dont think i need it for anything so i left it out | term[constant]*)
| At_rel of term * rel * term
| At_index of term * int (* more fitting name *)
and rel =
(* rel: = | < | >*)
| Rel_eq
| Rel_lt
| Rel_gt
and term = 
(* term: term op term | identifier | ∼ term | constant *)
| Term_op     of term * op * term
| Term_var    of string
| Term_neg    of term
| Term_const  of int
and op = 
(* op: & | | | ⊕ | + | - | · | / | >> | <<*)
| Op_and
| Op_or
| Op_xor
| Op_add
| Op_sub
| Op_mul
| Op_div
| Op_shiftl
| Op_shiftr

(*2- tokens and tokenizer*)
type token =
| TINT of int
| TIDENT of string | TLBRACK | TRBRACK 
| TTRUE | TFALSE
| TNOT | TAND | TOR
| TSHR | TSHL
| TTILDE | TLAND | TLOR | TLXOR
| TADD | TSUB | TMUL | TDIV
| TEQ | TLT |TGT
| TLPAREN | TRPAREN
| TNEWLINE | TEOF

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

    (*i just copied the unicode from the book. If yoda doesnt use them I'll be a little disappointed *)
    (*2 - map to token *)
    begin match c with 
    | ' ' | '\n' | '\t' | '\r' -> ()
    (*formulas*)
    | '\194' when !pos + 1 < n && (s.[!pos + 1] = '\172') -> tokens := TNOT :: !tokens (* ¬ *); pos := !pos + 1
    | '\226' when !pos + 2 < n && (s.[!pos+1] = '\136') && (s.[!pos+2] = '\167') -> tokens := TAND :: !tokens (* ∧ *); pos := !pos + 2
    | '\226' when !pos + 2 < n && (s.[!pos+1] = '\136') && (s.[!pos+2] = '\168') -> tokens := TOR :: !tokens (* ∨ *); pos := !pos + 2
    | '(' -> tokens := TLPAREN :: !tokens
    | ')' -> tokens := TRPAREN :: !tokens
    (*rel*)
    | '=' -> tokens := TEQ :: !tokens
    | '>' when !pos + 1 < n && s.[!pos+1] = '>' -> tokens := TSHR :: !tokens; incr pos
    | '>' -> tokens := TGT :: !tokens
    | '<' when !pos + 1 < n && s.[!pos+1] = '<' -> tokens := TSHL :: !tokens; incr pos
    | '<' -> tokens := TLT :: !tokens
    (*terms*)
    | '~' -> tokens := TTILDE :: !tokens
    | '&' -> tokens := TLAND :: !tokens
    | '|' -> tokens := TLOR :: !tokens
    | '+' -> tokens := TADD :: !tokens
    | '-' -> tokens := TSUB :: !tokens
    | '\194' when !pos + 1 < n && s.[!pos+1] = '\183' -> tokens := TMUL :: !tokens; incr pos
    | '/' -> tokens := TDIV :: !tokens
    | '\226' when !pos + 2 < n && (s.[!pos+1] = '\138') && (s.[!pos+2] = '\149')  -> tokens := TLXOR :: !tokens (* ⊕ *); pos := !pos + 2
    | '[' -> tokens := TLBRACK :: !tokens
    | ']' -> tokens := TRBRACK :: !tokens
    | c when is_alpha c -> 
      (*alpha char: *)
      let start = !pos in
      while !pos < n && is_alphanumeric s.[!pos] do
        incr pos
      done;
      tokens := TIDENT (String.sub s start (!pos-start)) :: !tokens;
      decr pos; (*so that we only increment once in the end*)
    | c when is_digit c ->
      (*digit*)
      let start = !pos in
      while !pos < n && is_digit s.[!pos] do
        incr pos
      done;
      tokens := TINT (int_of_string (String.sub s start (!pos-start))) :: !tokens;
      decr pos (*so that we only increment once in the end*)
    | c -> failwith (Printf.sprintf "unexpected char '%c' at pos %d" c !pos)
    end;
    (*3 - increment position *)
    incr pos;
    done;
    List.rev (TEOF :: !tokens)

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

  (*precedence ... follows the ast order for the most part*)
  let rec parse_formula () =
    let lhs = ref (parse_and_formula ()) in
    while peek () = TOR do
      advance (); 
      let rhs = parse_and_formula () in 
      lhs := For_or(!lhs, rhs)
    done;
    !lhs
  and parse_and_formula () =
    let lhs = ref (parse_not_formula ()) in
    while peek () = TAND do
      advance ();
      let rhs = parse_not_formula () in
      lhs := For_and (!lhs, rhs)
    done;
    !lhs
  and parse_not_formula () = 
    match peek () with 
    | TNOT -> advance (); For_not (parse_not_formula ())
    | _ -> parse_formula_atom ()
  and parse_formula_atom () = 
    match peek () with 
    | TLPAREN -> 
      let stash = !tokens in 
      begin 
        try 
          advance ();
          let f = parse_formula () in
          expect TRPAREN; 
          f
        with Failure _ -> 
          tokens := stash;
          parse_atom () (* pretend that nothing happened *)
      end
    | _ -> parse_atom ()
    
  and parse_atom () =
    let lhs = parse_or () in
    match peek () with 
      | TLBRACK ->
        advance ();
        let n = match peek () with TINT n -> advance (); n | _ -> failwith "expected constant" in
        expect TRBRACK;
        For_atom (At_index (lhs, n))
      | TLT -> advance (); let rhs = parse_or () in For_atom (At_rel (lhs, Rel_lt, rhs))
      | TGT -> advance (); let rhs = parse_or () in For_atom (At_rel (lhs, Rel_gt, rhs))
      | TEQ -> advance (); let rhs = parse_or () in For_atom (At_rel (lhs, Rel_eq, rhs))
      | _ -> failwith ("expected relation") (*what did you choke on?*)
  (*some of this is quite repetitive vvv , im pretty sure i could change it*)
  and parse_or () =
    let lhs = ref (parse_xor ()) in
    while peek () = TLOR do
      advance (); let rhs = parse_xor () in 
      lhs := Term_op (!lhs,Op_or ,rhs)
    done;
    !lhs
  and parse_xor () =
    let lhs = ref (parse_and ()) in
    while peek () = TLXOR do 
      advance ();
      let rhs = parse_and () in
      lhs := Term_op (!lhs,Op_xor ,rhs) 
    done;
    !lhs
  and parse_and () =
    let lhs = ref (parse_shift ()) in
    while peek () = TLAND do
      advance ();
      let rhs = parse_shift () in
      lhs := Term_op (!lhs,Op_and ,rhs) 
    done;
    !lhs
  and parse_shift () = 
    let lhs = ref (parse_add ()) in 
    while peek () = TSHL || peek () = TSHR do
      let op = if peek () = TSHL then Op_shiftl else Op_shiftr in 
      advance ();
      let rhs = parse_add () in 
      lhs := Term_op (!lhs, op, rhs)
    done;
    !lhs
  and parse_add () = 
    let lhs = ref (parse_mul ()) in 
    while peek () = TADD || peek () = TSUB do
      let op = if peek () = TADD then Op_add else Op_sub in 
      advance ();
      let rhs = parse_mul () in
      lhs := Term_op (!lhs, op, rhs)
    done;
    !lhs
  and parse_mul () =
    let lhs = ref (parse_unary ()) in
    while peek () = TMUL || peek () = TDIV do 
      let op = if peek () = TMUL then Op_mul else Op_div in 
      advance ();
      let rhs = parse_unary () in 
      lhs := Term_op (!lhs, op, rhs)
    done;
    !lhs
  and parse_unary () =
    match peek () with
    | TTILDE -> advance (); Term_neg(parse_unary ())
    | _ -> parse_tatom ()
  and parse_tatom () = 
    match peek () with 
    | TINT n -> advance (); Term_const n
    | TIDENT x -> advance (); Term_var x
    | TLPAREN ->
        advance ();
        let e = parse_or () in
        (*expect there to be a right parenthesis to match the left one after parsing the inside*)
        expect TRPAREN;
        e
    | _ -> failwith "parse error: expected term"
  in
  let f = parse_formula () in
  expect TEOF;
  f


(* environment for the variables  k,v = (NAME, BOOL VECTOR) *)
let env = Hashtbl.create 16
let index = ref 0
let clauses = ref ClauseSet.empty

(*some helpers*)
let fresh () = incr index; !index (*create fresh var*)
let add_clause lits = clauses := ClauseSet.add (LitSet.of_list lits) !clauses (*add the new clauses*)

let true_lit = let v = fresh () in add_clause [v]; v (*unit clause. constant truue variable*)
let false_lit = -true_lit


(* Tseytin_transformation - https://en.wikipedia.org/wiki/Tseytin_transformation *)
let g_not a = -a
(*these are pretty much the truth tables. xor and xnor are literally bruteforcing.*)
let g_and a b =
  let g = fresh () in
  add_clause [-g; a]; (* g -> a *)
  add_clause [-g; b]; (* g -> b *)
  add_clause [-a; -b; g]; (* a ∧ b -> g *)
  g
let g_or a b =
  let g = fresh () in
  add_clause [g; -a]; (* a -> g *)
  add_clause [g; -b]; (* b -> g *)
  add_clause [-g; a; b]; (* g -> a ∨ b *)
  g
let g_xor a b =
  let g = fresh () in
  add_clause [-a; -b; -g];
  add_clause [a; b; -g]; 
  add_clause [a; -b; g];
  add_clause [-a; b; g];
  g

let g_xnor a b =
  let g = fresh () in
  add_clause [-a; -b; g];
  add_clause [a; b; g]; 
  add_clause [a; -b; -g];
  add_clause [-a; b; -g];
  g
  
let big_and lits = Array.fold_left g_and true_lit lits
  

let create_bit_vec c w = (* write a constant c as a bit vector *)
  if c < 0 || (w < 62 && c >= 1 lsl w) then failwith "constant does not fit in width"; (*max for ocaml int is 63 bits,*)
  Array.init w (fun i -> if (c lsr i) land 1 = 1 then true_lit else false_lit) 

let check_same_width v1 v2 = if Array.length v1 <> Array.length v2 then failwith "width mismatch"
  
let v_eq v1 v2 =  
  check_same_width v1 v2;
  big_and (Array.map2 (fun a b -> g_xnor a b) v1 v2)

let v_lt v1 v2 = 
  (*checking from the least significant bit to the most significant bit*)
  check_same_width v1 v2;
  let r = ref false_lit in (* flag represents if the low v1 is indeed lower than the low v2*)
  Array.iteri (fun i a -> 
    let b = v2.(i) in
    (* two ways to tell if v1 < v2*)
    (* a)  a < b : true only when b = 1 and a = 0,  
     *     -a ^ b : by de morgan ==> -(-a ^ b) <=> a v -b <=> b -> a 
     *     |> not(b -> a) is the same as a < b *)
    (*     a   |  b   |  (b -> a)  |  ~(b -> a) *)
    (*     0   |  0   |     1      |      0
     *     0   |  1   |     0      |      1
     *     1   |  0   |     1      |      0
     *     1   |  1   |     1      |      0     *)
        
    let a_lt_b = g_and (-a) b in 
    (* b) the other way is if we have a tie *)
    (*    a = b.. in that case we have to see what was previously assigned to r *)
    (*    xor is true for a =/= b. so we do xnor a b, and conjoin with the value of r*)
    (*    and (xnor a b) r  ===> will be 0 if a > b, and 1 if a < b*)
    let a_tie_b = g_and (g_xnor a b) !r in
    r := g_or a_lt_b a_tie_b
    ) v1;
  !r

(* multiplexer as a gate : if s then a else b*)
let g_mux s a b = g_or (g_and s a) (g_and (-s) (b))

(* full adder : adding 2 bits and the carry in *)
let full_adder a b c = 
  let x = g_xor a b in 
  (g_xor x c, g_or (g_and a b) (g_and x c))

(* ripple : sum mod 2^width, carry out*)
let v_add_carry v1 v2 carry_in = 
  let w = Array.length v1 in (*v_div calls v_sub, which calls this one, with WIDTH + 1 BITS*)
  let sum = Array.make w false_lit in 
  let carry = ref carry_in in 
  for i = 0 to width - 1 do
    let (si, ci) = full_adder v1.(i) v2.(i) !carry in 
    sum.(i) <- si; carry := ci  (*progpagate the carry*)
  done;
  (sum, !carry)

let v_add a b = fst (v_add_carry a b false_lit)
let v_sub a b = fst (v_add_carry a (Array.map g_not b) true_lit) (* a + -b + 1*)

(* shift left by a fixed k*)
let shift_const left v k = 
  Array.init width (fun i -> 
    let j = if left then i - k else i + k in
    if j >= 0 && j < width then v.(j) else false_lit)

let v_mul a b = 
  let acc = ref (Array.make width false_lit) in
  (* shift and add *)
  for i = 0 to width - 1 do (*kind of like when you do it on paper?*)
    let pp = Array.map (fun x -> g_and x b.(i)) (shift_const true a i) in
    acc := v_add ! acc pp
  done;
  !acc

(* shifts by a variable amount, either left or right, label is just for better readability*)
let v_shift ~left vec amount = 
  let res = ref vec in
  let overflow = ref false_lit in
  Array.iteri 
    ( fun k s ->
      if 1 lsl k < width then res := Array.map2 (g_mux s) (shift_const left !res (1 lsl k) ) !res
      else overflow := g_or !overflow s
  ) amount; 
  Array.map (fun r -> g_and (-(!overflow)) r) !res

(* textbook long div*)
let v_div a b = 
  let b' = Array.append b [| false_lit |] in
  let result = ref (Array.make (width + 1) false_lit) in (*one more bit*)
  let quocient = Array.make width false_lit in 
  for i = width - 1 downto 0 do
    let sh = Array.append [| a.(i) |] (Array.sub !result 0 width) in
    let gt_or_eq = g_not (v_lt sh b') in
    quocient.(i) <- gt_or_eq;
    result := Array.map2 (g_mux gt_or_eq) (v_sub sh b') sh
  done;
  quocient

let interpret ast =
  (*it pains me to erase so much...*)
  (* to predetermine the width that will be used to build vectors *)
  (* let rec width_of t = match t with
  | Term_var s -> Some (Array.length (Hashtbl.find env s))
  | Term_const _ -> None
  | Term_neg t -> width_of t
  | Term_op (a, _, b) -> match width_of a with Some w -> Some w | None -> width_of b
  in
  let pair_width t1 t2 hint = 
    match width_of t1, width_of t2 with 
    | Some w, _ | None, Some w -> Some w
    | None, None -> hint (*on the worst case scenario: there will be no hint and the program dies*)
  in *)

  let rec declare_form = function (*pre-pass just to add variables to the env first*)
    | For_or (a, b) | For_and (a, b) -> declare_form a; declare_form b
    | For_not f -> declare_form f
    | For_atom _ -> ()
  in

  let rec int_atom = function
    | At_index (t, n) ->
      let v = int_term (Some width) t in
      if n < 0 || n >= width then failwith "bit index out of range";
      v.(n)
    | At_rel (t1, r, t2) ->
      (*t1 or t2 could be constants or variables though...*)
      let v1 = int_term (Some width) t1 in 
      let v2 = int_term (Some width) t2 in
      match r with
        | Rel_eq -> v_eq v1 v2
        | Rel_lt -> v_lt v1 v2
        | Rel_gt -> v_lt v2 v1

  and int_term hint ast =  (*returns arrays of literals *)
    match ast with
    | Term_var (s) -> 
      begin match Hashtbl.find_opt env s with 
      | Some v -> v 
      | None -> (* failwith (Printf.sprintf "%s was never declared in the scope" s) *)
          (*create a new one..*)
          let vec = (Array.init width (fun _ -> fresh ())) in
          Hashtbl.replace env s vec;
          vec
    end 
    | Term_neg (t) -> Array.map g_not (int_term hint t)
    | Term_const (c) ->
      let w = match hint with
      | Some v -> v
      | None -> failwith "expected Some hint on the vector size"
      in
      create_bit_vec c w
    | Term_op (t1, o, t2) -> (*t1 and t2 could also be variables *)
      let v1 = int_term hint t1 in
      let v2 = int_term hint t2 in
      check_same_width v1 v2;
      begin match o with 
      | Op_and -> Array.map2 g_and v1 v2 
      | Op_or -> Array.map2 g_or v1 v2
      | Op_xor -> Array.map2 g_xor v1 v2
      | Op_add -> v_add v1 v2
      | Op_sub -> v_sub v1 v2
      | Op_mul -> v_mul v1 v2
      | Op_div -> v_div v1 v2
      | Op_shiftl -> v_shift ~left:true v1 v2
      | Op_shiftr -> v_shift ~left:false v1 v2
      end
  and int_form ast = 
    match ast with
    | For_or(f1, f2) -> g_or (int_form f1) (int_form f2)
    | For_and (f1, f2) -> g_and (int_form f1) (int_form f2)
    | For_not (f) -> g_not (int_form f)
    | For_atom (a) -> int_atom a
  in
  declare_form ast; (*will update the env*)
  add_clause [int_form ast] (*now we can run..*)
  

let _run test = 
  let fmt_stdout = Format.std_formatter in
  let fmt_stderr = Format.err_formatter in
  begin
    match solve test with
    | Some assign -> 
      (* let assign = List.sort_uniq (fun a b -> compare (abs a) (abs b)) assign in 
      let substrs = List.map (fun lit -> Printf.sprintf "x%d = %d" (abs lit) (if lit > 0 then 1 else 0)) (assign) in
      Format.fprintf fmt_stdout "SAT\n"; 
      let vars_to_print = String.concat ", " substrs in
      (Format.fprintf fmt_stderr "%s\n" vars_to_print)  *)
      (*the individual variables become unreadable for me at some point*)

      Format.fprintf fmt_stdout "SAT\n"; 

      let _print_in_dec () = 
        Hashtbl.iter (fun name bits ->
        let value = ref 0 in
        Array.iteri (fun i v ->
          if List.mem v assign then value := !value lor (1 lsl i)
        ) bits;
        Format.fprintf fmt_stderr "%s = %d\n" name !value
        ) env
      in
      let _print_in_bin () = 
        Hashtbl.iter (fun name bits ->
          let n = Array.length bits in
          let value = ref (String.init n (fun i ->
            if List.mem bits.(n - 1 - i) assign then '1' else '0')) in
          Format.fprintf fmt_stderr "%s = %s\n" name !value
        ) env
      in
      _print_in_bin ()(*;
      _print_in_dec ()*)
    | None -> Format.fprintf fmt_stdout "UNSAT\n" 
  end;
  Format.pp_print_flush fmt_stdout ();
  Format.pp_print_flush fmt_stderr ()

let () =
  let _read_all () = 
    let buf = Buffer.create 1024 in
    (try
      while true do 
        Buffer.add_string buf (input_line stdin);
        Buffer.add_char buf '\n'
      done
    with End_of_file -> ());
    Buffer.contents buf 
  in

  (*1 - parse*)
  let _input = parse_bit_vector_expr (ref (tokenize (_read_all ()))) in

  (*2 - "interpret" *)
  interpret _input;

  (*3 - solve*)
  _run !clauses
    
(* --- apontamentos aula
  flattening bit-vector arithmetic
    a b i
    | | |
    [FA]
    |  |
    o  s

  _full_adder____
  s = (a+b+i) mod 2 = a xor b xor i
  o = (a+b+i) div 2 = a . b + a . i + b . i

  os blocos são encadeados : 8 bit ripple carry adder


*)