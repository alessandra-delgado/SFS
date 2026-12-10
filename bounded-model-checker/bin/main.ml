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
  
let simplify_many formula lits =
  formula
  |> ClauseSet.filter (fun c -> LitSet.disjoint c lits)
  |> ClauseSet.map (fun c -> LitSet.filter (fun l -> not (LitSet.mem (-l) lits)) c)

let rec propagate_unit formula assignments =
  let units = ClauseSet.fold (fun c acc ->
    if LitSet.cardinal c = 1 then LitSet.union c acc else acc) formula LitSet.empty in
  if LitSet.is_empty units then (formula, assignments)
  else if LitSet.exists (fun l -> LitSet.mem (-l) units) units then
    (ClauseSet.singleton LitSet.empty, assignments)   (* conflict *)
  else
    propagate_unit (simplify_many formula units) (LitSet.elements units @ assignments)

(* commented out because might be useful in the future again *)
(*   let eliminate_pure formula assignments =
    let all_literals formula = 
      ClauseSet.fold (fun c acc -> LitSet.union c acc) formula LitSet.empty
    in
    let pure_literals formula =
      let all = all_literals formula in
      LitSet.filter (fun l -> not (LitSet.mem (-l) all)) all
    in
  let pures = pure_literals formula in
  LitSet.fold (fun lit (f, assign) -> (simplify_formula f lit, lit :: assign)) pures (formula, assignments) *)

let decision_vars : int list ref = ref []
let choose_literal formula =
  let all = ClauseSet.fold (fun c acc -> LitSet.union c acc) formula LitSet.empty in
  match List.find_opt (fun v -> LitSet.mem v all || LitSet.mem (-v) all) !decision_vars with
  | Some v -> v
  | None ->  (* só sobram gates: qualquer um serve *)
      LitSet.min_elt (ClauseSet.choose formula)

let rec dpll formula assignments =
  let f, assign = propagate_unit formula assignments in
  if ClauseSet.is_empty f then Some assign
  else if ClauseSet.exists LitSet.is_empty f then None
  else let lit = choose_literal f in
  match dpll (simplify_formula f lit) (lit :: assign) with
  | Some result -> Some result
  | None -> dpll (simplify_formula f (-lit)) (-lit :: assign)

let solve f = dpll f []

let clause lits = LitSet.of_list lits
let formula clauses = ClauseSet.of_list clauses

(* ------------------------------------------------- *)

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
| For_distinct of term list
| For_range of int * int * term list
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
  
(* d -> a xor b (2 clauses )*)
let g_xor_pos a b =
  let d = fresh () in
  add_clause [-d; a; b];
  add_clause [-d; -a; -b];
  d

(* v1 <> v2, assert: at least on bit differs *)
let assert_neq v1 v2 =
  check_same_width v1 v2;
  add_clause (Array.to_list (Array.map2 g_xor_pos v1 v2))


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
  for i = 0 to w - 1 do
    let (si, ci) = full_adder v1.(i) v2.(i) !carry in 
    sum.(i) <- si; carry := ci  (*progpagate the carry*)
  done;
  (sum, !carry)

let v_add a b = fst (v_add_carry a b false_lit)
let v_sub a b = fst (v_add_carry a (Array.map g_not b) true_lit) (* a + -b + 1*)

(* shift left by a fixed k*)
let shift_const left v k = 
  let w = Array.length v in
  Array.init w (fun i -> 
    let j = if left then i - k else i + k in
    if j >= 0 && j < w then v.(j) else false_lit)

let v_mul a b = 
  let w = Array.length a in
  let acc = ref (Array.make w false_lit) in
  (* shift and add *)
  for i = 0 to w - 1 do (*kind of like when you do it on paper?*)
    let pp = Array.map (fun x -> g_and x b.(i)) (shift_const true a i) in
    acc := v_add ! acc pp
  done;
  !acc

(* shifts by a variable amount, either left or right, label is just for better readability*)
let v_shift ~left vec amount = 
  let w = Array.length vec in (*might as well*)
  let res = ref vec in
  let overflow = ref false_lit in
  Array.iteri 
    ( fun k s ->
      if 1 lsl k < w then res := Array.map2 (g_mux s) (shift_const left !res (1 lsl k) ) !res
      else overflow := g_or !overflow s
  ) amount; 
  Array.map (fun r -> g_and (-(!overflow)) r) !res

(* textbook long div*)
let v_div a b = 
  let w = Array.length a in
  let b' = Array.append b [| false_lit |] in
  let result = ref (Array.make (w + 1) false_lit) in (*one more bit*)
  let quocient = Array.make w false_lit in 
  for i = w - 1 downto 0 do
    let sh = Array.append [| a.(i) |] (Array.sub !result 0 w) in
    let gt_or_eq = g_not (v_lt sh b') in
    quocient.(i) <- gt_or_eq;
    result := Array.map2 (g_mux gt_or_eq) (v_sub sh b') sh
  done;
  quocient

(* ----- A03 ------------------------------------------------------------------------------------------------------------------------ *)
(* args: ./<program> <file.while> <file.prop> --max-bound K *)
(* so we no longer have global width in the args, and each variable declares its own width -- i wonder how this will affect the previous stuff *)
(* 1. Parse <file.while> and check it (labels must be unique, widths must be positive and constants must fit in those widths) 
      We should also parse <file.prop> after parsing the first one, and check it (mentioned labels should exist, variables must be declared, constants must fit the variable's width)*)
(* 2. Compile to a control flow graph (CFG):
      . the program counter (pc) holds the location that is about to execute -- i always think of goto targets
    To achieve this:
      - number every statement (including nested ones in if/while bodies) with a location, and HALT gets the last number
      - give every instruction a location number and make HALT the last one
      - pc needs ceil(log2(no of locations)) bits. Unused bit patterns will be unreachable because no rules will be computed for these.
      - we need a lookup table for (label,location), so that we can later encode "at(label)" as pc == location. On if/while, the label is the condition check.
      - each location has a transition rule that points to its successor (next statement, end of block, loop back to the while condition or HALT) 
        plus what happens to its variables:
          -> x := e   : pc' = successor, x' = e, and other variables are unchagned
          -> nondet   : pc' = successor, x' is unconstrained, and other variables are unchanged
          -> skip     : only the pc changes
          -> if/while : we take one step, and the variables are unchanged. 
                        Let c be the condition to evaluated on the current state:
                          if c holds, then pc' goes to the then/body start;
                          if c does not hold, then pc' goes to the else branch or exit
          -> HALT     : pc' = HALT, variables are unchanged
      - empty blocks/branches take no execution step, and their successor is just whatever follows them *)
  

(* 3. Build the formulas that the solver will receive:
      - init s          : pc == entry and every variable == its declared value
      - transition s s' : for every location L, (pc == L) -> rule_L(s, s').
                          rule_L is a conjunction of equalities between bit vectors of s' and expressions over s (step (2)). Implication a -> b is ~a | b.
      - pc leq HALT is asserted for each state. It theoretically is redundant because unused pc patterns are unreachable from init, but keeps the requirement explicit *)

(*havent thought much about the rest*)
(* 4. Unroll to depth k --> we build bmc formula but without the phi property, so:
      - Init(s0) & T(s0, s1,) & ... & T(sk-1, sk) & LoopConstraints_k
      - we create fresh vector for the states 0 to k
      - loopconstraints_k are the selectors l1...lk that say the path loops back, with s_j-1 == s_k on all bits
        At most one is true. so if none are true there is a finite prefix. on its own this is satisfiable by any execution. *)

(* 5. We add the property part to (4): encode the formula psi as a positive normal form of (not phi) over the path from (4).
      We need to find a path that violates phi, so we search for a witness of NOT phi on the path from (4).
      the encoding would give a literal psi_0, that means that psi holds at pos 0. 
       - If we assert it together with (4), then we are asking the solver for an execution that satisfies (not phi) and if it is found then this execution is the counterexample.
      for exmaple phi = G (x < 4), psi = at some point x >= 4
       the papers trick is not to reencode psi for every loop. so instead:
       - every subformula f gets one literal per position i = 0 .. k (val_f at i), and we do it backwards, from k down to 0, because X, U and R at i look at i+1 . these literals should be memoised (? is that the workd) so that a subformula is never encoded twice
       - the annoying part s position k+1, which doesnt exist. if loop l is selected then s_k goes back to s_l, so -> what happens at k+1 actually happens at l. wrap p = (l1 and p.(1)) or (l2 and p.(2)) or .... and if no selector is true then wrap is false (finite prefix)
        - atoms: just look at the state i (pc == location, or evaluate the comparison over the vars of s_i). not is only  on atoms thanks to nnf
        - X g: val.(i) = g(i+1), and at k it is wrap g
        - U (a,b) : val.(i) = b.(i) or (a.(i) and val.(i+1)) = "b now, or a now and U later". at k the later will be a wrap but it catnt just be wrap of val itself, because that would be circular, and U could be true by looping forever without b ever happening. we make an aux going backwrads with aux.(k+1) = false : aux.(i) = b.(i) or a.(i) and aux.(i+1) and use wrap aux at k. being false at the start means b will have to show up inside the loop
        - R (a,b): val.(i) = b.(i) and (a.(i) or val.(i+1)). this is another aux but at k+1 it is true, meaning that b can hold forever)
        - F g is (true U g) and G g is (false R g), so no extra cases are made.
        - at the end, we assert val_psi.(0) and thats the psi_0 . if a selector is true it means psi holds in the lasso s_0...s_k with s_k -> s_l. if none is true it means the finite prefix is enough for psi to hold no matter how it continues (not that the program died)...
       the loop selectores are already inside the wraps so no need for "or over l of (l_l and psi encoded with loop l)"
      
*)

(* 6. Solve and decode, with the formula and constraints gotten from the previous steps:
      SAT   -> read pc and variables of each state from the model, print LTL COUNTEREAMPLE to stdout and the trace to stderr, and stop for the given property
      UNSAT -> try k+1; after K print LTL NO COUNTEREXAMPLE UP TO K*)

(* !NOTE: steps 1-3 should run once per program. but  4-6 repeat for each property and each depth k = 0..K, until a counterexample is found. *)
(* https://fmv.jku.at/papers/LatvalaBiereHeljankoJunttila-FMCAD04.pdf *)



(*ive brought the things im chaging down, so i dont keep going up and down the wall text above*)

(* 2*- tokens and tokenizer*)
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
| TCOMMA
(* the constructors for a03*)
| TVAR | TBEGIN | TEND | TIF | TTHEN | TELSE | TWHILE | TDO | TSKIP | TNONDET | TCHECK 
| TLTLKW | TX | TF | TG | TU | TAT | THALTED
| TCOLON | TSEMICOLON | TASSIGN

(* i was used to using tables in ocamlex*)
let no_keywords : (string, token ) Hashtbl.t = Hashtbl.create 1
let a03_keywords : (string, token) Hashtbl.t = 
  let h = Hashtbl.create 32 in 
  List.iter (fun (k,t) -> Hashtbl.add h k t) 
    ["var", TVAR; "begin", TBEGIN; "end", TEND; "if", TIF; "then", TTHEN;
      "else", TELSE; "while", TWHILE; "do", TDO; "skip", TSKIP;
      "nondet", TNONDET; "check", TCHECK; "LTL", TLTLKW;
      "X", TX; "F", TF; "G", TG; "U", TU; "at", TAT; "halted", THALTED;
      "not", TNOT; "and", TAND ];
  h

(*global tokens ref*)
let tokens = ref []
let ntokens = ref 0  

let tokenize ?(keywords = no_keywords) s = 
  tokens := [];
  let n = String.length s in 
  let pos = ref 0 in 
  let is_digit c = c >= '0' && c <= '9' in
  let is_alpha c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') in
  let is_alphanumeric c = is_alpha c || is_digit c || c = '_' in (* i might want to type things like_this *)
  while !pos < n do
    (*1 - get current char*)
    let c = s.[!pos] in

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
    | ',' -> tokens := TCOMMA :: !tokens
    | ':' when !pos + 1 < n && s.[!pos+1] = '=' -> tokens := TASSIGN :: !tokens; incr pos
    | ':' -> tokens := TCOLON :: !tokens
    | ';' -> tokens := TSEMICOLON :: !tokens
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
      (*keywords are reserved words and must not be confused for identifiers*)
      let word = String.sub s start (!pos - start) in 
      tokens := (match Hashtbl.find_opt keywords word with 
        | Some t -> t 
        | None -> TIDENT word) :: !tokens;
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
    ntokens := List.length !tokens; 
    tokens := List.rev (TEOF :: !tokens)

(* peek the next token, returns that same token*) 
let peek () = match !tokens with 
  | t :: _ -> t
  | [] -> TEOF
(* remove head token, return rest *)
let advance () = match !tokens with 
  | _ :: tl -> tokens := tl
  | [] -> () 

(* expect the next token to be t: if this happens, then advance*)
let current_file = ref "" (* just for debug *)
let expect t =
  if peek () = t then advance ()
  else failwith (Printf.sprintf "%s: parse error at token #%d" !current_file (!ntokens - List.length !tokens + 1)) (*also just for debug*)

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
  | TIDENT "distinct" -> 
    advance (); expect TLPAREN;
    let ts = ref [parse_or ()] in
    while peek () = TCOMMA do advance (); ts := parse_or () :: !ts done;
    expect TRPAREN;
    For_distinct (List.rev !ts)
  | TIDENT "range" -> 
    advance (); expect TLPAREN;
    let num () = match peek () with TINT n -> advance ();
    n | _ -> failwith "expected constant" in
    let lo = num () in expect TCOMMA;
    let hi = num () in
    let ts = ref [] in
    while peek () = TCOMMA do advance (); ts := parse_or () :: !ts done;
    expect TRPAREN;
    For_range (lo, hi, List.rev !ts)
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
    | _ -> failwith ("expected relation")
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

let parse_bit_vector_expr tokens' =
  tokens := !tokens';
  let rec top () = 
    let f = parse_formula () in
    if peek () = TEOF then f else For_and (f, top ())
  in
  let f = top () in
  expect TEOF;
  f



(* env lookup is to find a var in the env -- i put it out of int_term*)
let env_lookup s = match Hashtbl.find_opt env s with 
  | Some v -> v 
  | None -> (* failwith (Printf.sprintf "%s was never declared in the scope" s) *)
      (*create a new one..*)
      let vec = (Array.init width (fun _ -> fresh ())) in
      Hashtbl.replace env s vec;
      vec 

let rec width_of ~lookup = function
  | Term_var s -> Some (Array.length (lookup s))
  | Term_const _ -> None
  | Term_neg t -> width_of ~lookup t
  | Term_op (a, _, b) ->
      (match width_of ~lookup a with Some w -> Some w | None -> width_of ~lookup b)

let pair_width ~lookup t1 t2 =
  match width_of ~lookup t1, width_of ~lookup t2 with
  | Some w, _ | None, Some w -> Some w
  | None, None -> Some width   

(* these are now out of interpret because they needed to be visible vvvv*)
let rec int_term ~lookup hint ast =  (*returns arrays of literals *)
    match ast with
    | Term_var (s) -> lookup s
    | Term_neg (t) -> Array.map g_not (int_term ~lookup hint t)
    | Term_const (c) ->
      let w = match hint with
      | Some v -> v
      | None -> failwith "expected Some hint on the vector size"
      in
      create_bit_vec c w
    | Term_op (t1, o, t2) -> (*t1 and t2 could also be variables *)
      let v1 = int_term ~lookup hint t1 in
      let v2 = int_term ~lookup hint t2 in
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

let rec int_atom ~lookup = function
    | At_index (t, n) ->
      let w = width_of ~lookup t in
      let v = int_term ~lookup w t in
      if n < 0 || n >= (Option.get w) then failwith "bit index out of range";
      v.(n)
    | At_rel (t1, r, t2) ->
      (*t1 or t2 could be constants or variables though...*)
      let w = pair_width ~lookup t1 t2 in 
      let v1 = int_term ~lookup w t1 in 
      let v2 = int_term ~lookup w t2 in
      match r with
        | Rel_eq -> v_eq v1 v2
        | Rel_lt -> v_lt v1 v2
        | Rel_gt -> v_lt v2 v1
    
let rec int_form ~lookup ast = 
  match ast with
  | For_or(f1, f2) -> g_or (int_form ~lookup f1) (int_form ~lookup f2)
  | For_and (f1, f2) -> g_and (int_form ~lookup f1) (int_form ~lookup f2)
  | For_not (f) -> g_not (int_form ~lookup f)
  | For_atom (a) -> int_atom ~lookup a
  | For_distinct _ | For_range _ -> failwith "distinct/range are only supported at top level"

let interpret ast =  
  let lookup = env_lookup in 
  let int_term = int_term ~lookup in 
  let int_form = int_form ~lookup in  (*just so i dont have to change the calls in assert_form*)
  let rec assert_form ast = (* assert formula *)
    match ast with
    | For_and (a, b) -> assert_form a; assert_form b
    | For_distinct ts ->
        let vs = Array.of_list (List.map (int_term (Some width)) ts) in
        let n = Array.length vs in
        for p = 0 to n - 1 do
          for q = p + 1 to n - 1 do assert_neq vs.(p) vs.(q) done
        done
    | For_range (lo, hi, ts) ->
        List.iter (fun t ->
          let v = int_term (Some width) t in
          (* proíbe cada valor fora de [lo,hi]: 1 cláusula por valor, 0 gates *)
          for x = 0 to (1 lsl width) - 1 do
            if x < lo || x > hi then
              add_clause (List.init width (fun k ->
                if (x lsr k) land 1 = 1 then -v.(k) else v.(k)))
          done) ts
    | For_atom (At_rel (t1, Rel_eq, t2)) ->
        let v1 = int_term (Some width) t1 and v2 = int_term (Some width) t2 in
        Array.iter2 (fun a b -> add_clause [-a; b]; add_clause [a; -b]) v1 v2
    | For_not (For_atom (At_rel (t1, Rel_eq, t2))) ->
        assert_neq (int_term (Some width) t1) (int_term  (Some width) t2)
    | f -> add_clause [int_form f]
  in
  assert_form ast (* encodes what is required to be true -- ASSERTS THE WHOLE FORMULA. *)


type instr = (* these are not covered, but they're needed so i cant really cut corners anymore *)
  | Skip
  | Assign of string * term
  | Nondet of string
  | If of formula * block * block
  | While of formula * block
and stmt = { label : string option; instr : instr } (* because labels are optional -- (label ":")? instruction*)
and block = stmt list (* a block of statements is not the entire program, yet, because we need to tell what are the declared variables --  statement (";" statement)**)

type decl = { name : string; width : int; init : int } (*"var" identifier ":" width "=" constant ";"*)
type program = { decls : decl list; body : block } (*declaration* "begin" block "end"*)
(*linear temporal logic type*)
type ltl = 
  | AtLoc of string
  | LAtom of atom
  | LNot of ltl
  | LAnd of ltl * ltl
  | LOr of ltl * ltl
  | X of ltl 
  | F of ltl
  | G of ltl
  | U of ltl * ltl
  | R of ltl * ltl
  | Halted

(*this is used by .while*)
let rec parse_block () = 
  let stmts = ref [parse_stmt ()] in 
  while peek () = TSEMICOLON do
    advance ();
    stmts := parse_stmt () :: !stmts
  done;
  List.rev !stmts
  and parse_stmt () =
    let label = match !tokens with 
    | TIDENT l :: TCOLON :: _ -> advance (); advance (); Some l
    | _ -> None
  in 
  {label; instr = parse_instr ()}
  and parse_instr () = 
    match peek () with 
    | TSKIP -> advance (); Skip
    | TIF -> advance ();
      let cond = parse_formula () in 
      expect TTHEN;
      let t = parse_block () in
      expect TELSE;
      let e = parse_block () in 
      expect TEND;
      If (cond, t, e)
    | TWHILE -> 
      advance ();
      let cond = parse_formula () in
      expect TDO;
      let block = parse_block () in 
      expect TEND;
      While (cond,block)
    | TIDENT x -> 
      advance (); expect TASSIGN;
      if peek () = TNONDET then begin
        advance (); expect TLPAREN; expect TRPAREN; Nondet x 
      end else Assign (x, parse_add ())
    | _ -> failwith "expected instruction"

(*this one is used by both*)
let ident () = match peek () with 
  | TIDENT s -> advance (); s 
  | _ -> failwith "expected identifier"

let num () = match peek () with 
  | TINT s -> advance (); s 
  | _ -> failwith "expected number"

(* only used for parsing .while *)
let parse_program () : program = 

  let decls = ref [] in 
  while peek () = TVAR do
    advance ();
    let name = ident () in  
    expect TCOLON;
    let width = num () in
    expect TEQ;
    let init = num () in 
    expect TSEMICOLON;
    decls := {name; width; init} :: !decls
  done;
  expect TBEGIN;
  let body = parse_block () in 
  expect TEND;
  expect TEOF;
  {decls = List.rev !decls; body}

(*only used for parsing .prop ltl*)
let rec parse_ltl () = 
  let lhs = ref (parse_ltl_until ()) in
  while peek () = TAND do
    advance ();
    lhs := LAnd (!lhs, parse_ltl_until ()) (*and is left associative*)
  done;
  !lhs
  and parse_ltl_until () =
  let lhs = ref (parse_ltl_unary ()) in
  while peek () = TU do
    advance ();
    lhs := U (!lhs, parse_ltl_unary ())
  done;
  !lhs
  and parse_ltl_unary () = 
    match peek () with 
    | TNOT -> advance (); LNot (parse_ltl_unary ())
    | TX -> advance (); X (parse_ltl_unary ())
    | TF -> advance (); F (parse_ltl_unary ())
    | TG -> advance (); G (parse_ltl_unary ())
    | _ -> parse_ltl_atom ()
  and parse_ltl_atom () = 
    match peek () with 
    | THALTED -> 
      advance (); 
      Halted
    | TAT -> 
      advance (); 
      expect TLPAREN; let l = ident () in expect TRPAREN; AtLoc l
    | TLPAREN -> 
      let stash = !tokens in 
      begin try 
        advance ();
        let f = parse_ltl () in
        expect TRPAREN; f
      with Failure _ -> tokens := stash; parse_ltl_relation () (*parenthesis backtrack*)
    end
    | _ -> parse_ltl_relation ()
  and parse_ltl_relation () = 
    (*we may reuse parse_atom*)
    match parse_atom () with 
    | For_atom a -> LAtom a 
    | _ -> failwith "expected a relation"


let parse_props () : ltl list = 
  let checks = ref [] in 
  while peek () = TCHECK do
    advance (); expect TLTLKW;
    checks := parse_ltl () :: !checks;
    expect TSEMICOLON
  done;
  if !checks = [] then
    failwith "expected at least one check";
  expect TEOF;
  List.rev !checks

  

(* check duplicates, width must be >= 1, and if initial values fit *)
let check_decls prog =
  let seen = Hashtbl.create 16 in
  List.iter (fun d ->
    if Hashtbl.mem seen d.name then failwith ("duplicate variable " ^ d.name);
    if d.width < 1 then failwith ("variable " ^ d.name ^ ": width must be positive");
    if d.init < 0 || (d.width < 62 && d.init >= 1 lsl d.width) then
      failwith ("variable " ^ d.name ^ ": initial value does not fit");
    Hashtbl.add seen d.name ()) prog.decls

(* --2 -----------------*)
type rule = 
  | RAssign of string * term * int (* x := e, successor *)
  | RNondet of string * int
  | RSkip of int 
  | RBranch of formula * int * int (* cond, then/body start, else/exit *)
  | RHalt

let rec count_block b = List.fold_left (fun a s -> a + count_stmt s) 0 b
and count_stmt s = match s.instr with
  | If (_, t, e) -> 1 + count_block t + count_block e
  | While (_, b) -> 1 + count_block b
  | _ -> 1

let find_decl decls x =
  match List.find_opt (fun d -> d.name = x) decls with
  | Some d -> d | None -> failwith ("unknown variable " ^ x)

let rec width_of_term decls = function
  | Term_var x -> Some (find_decl decls x).width
  | Term_const _ -> None
  | Term_neg t -> width_of_term decls t
  | Term_op (a, _, b) ->
      (match width_of_term decls a, width_of_term decls b with
       | Some w1, Some w2 -> if w1 <> w2 then failwith "width mismatch"; Some w1
       | Some w, None | None, Some w -> Some w
       | None, None -> None)

let rec check_consts w = function
  | Term_const c ->
      if c < 0 || (w < 62 && c >= 1 lsl w) then
        failwith (Printf.sprintf "constant %d does not fit in %d bits" c w)
  | Term_var _ -> ()
  | Term_neg t -> check_consts w t
  | Term_op (a, _, b) -> check_consts w a; check_consts w b

let check_atom decls = function
  | At_index _ -> failwith "bit index not allowed here"
  | At_rel (a, _, b) ->
      (match width_of_term decls a, width_of_term decls b with
       | Some w1, Some w2 when w1 <> w2 -> failwith "width mismatch"
       | Some w, _ | None, Some w -> check_consts w a; check_consts w b
       | None, None -> failwith "comparison needs at least one variable")

let rec check_formula decls = function
  | For_or (a, b) | For_and (a, b) -> check_formula decls a; check_formula decls b
  | For_not f -> check_formula decls f
  | For_atom a -> check_atom decls a
  | For_distinct _ | For_range _ -> failwith "not allowed here"

let rec check_block decls b = List.iter (check_stmt decls) b
and check_stmt decls s =
  match s.instr with
  | Skip -> ()
  | Nondet x -> ignore (find_decl decls x)
  | Assign (x, e) ->
      let w = (find_decl decls x).width in
      (match width_of_term decls e with
       | Some w' when w' <> w -> failwith ("width mismatch in assignment to " ^ x)
       | _ -> ());
      check_consts w e
  | If (c, t, e) -> check_formula decls c; check_block decls t; check_block decls e
  | While (c, b) -> check_formula decls c; check_block decls b

let rec check_ltl decls labels = function
  | AtLoc l -> if not (Hashtbl.mem labels l) then failwith ("unknown label " ^ l)
  | Halted -> ()
  | LAtom a -> check_atom decls a
  | LNot g | X g | F g | G g -> check_ltl decls labels g
  | LAnd (a, b) | LOr (a, b) | U (a, b) | R (a, b) ->
      check_ltl decls labels a; check_ltl decls labels b

let compile prog = 
  let halt = count_block prog.body in (*halt location*)
  let rules = Array.make (halt + 1) RHalt in (* all rules array *)
  let labels = Hashtbl.create 16 in (* (label,location) table*)
  let rec compile_block block start k =
    match block with  
    | [] -> ()
    | s :: r -> 
      let next = start + count_stmt s in 
      compile_statement s start (if r = [] then k else next); 
      compile_block r next k
  and compile_statement state loc succ = (*succ is succ loc*)
    begin 
      match state.label with
      | Some l -> 
        if Hashtbl.mem labels l then 
          failwith ("duplicate label " ^ l)
        else Hashtbl.add labels l loc
      | None -> ()
    end;
    match state.instr with 
    | Skip -> rules.(loc) <- RSkip succ 
    | Assign (x,e)-> rules.(loc) <- RAssign (x, e, succ)
    | Nondet x -> rules.(loc) <- RNondet (x, succ)
    | If (c, t, e) ->
      let t_start = loc + 1 in
      let e_start = t_start + count_block t in
      (*if there is no then block, jump to succ, if there is no else block jump to succ*)
      rules.(loc) <- RBranch (c, 
                             (if t = [] then succ else t_start), (*then*)
                             (if e = [] then succ else e_start)); (*else*)
      compile_block t t_start succ;
      compile_block e e_start succ;
    | While (c, b) -> 
      rules.(loc) <- RBranch (c, loc + 1, succ);
      compile_block b (loc + 1) loc (* the last body statement should loop back to the while *)
  in
  compile_block prog.body 0 halt;
  (rules, labels, halt) 

(* 3. --------- *)
(* now we start building the formulas.. lots of helpers*)
type state = { pc : int array; vars : (string, int array) Hashtbl.t }

let pc_width nlocs = (* ceils(log2 n locs), at least 1 *)
  let rec go b = if 1 lsl b >= nlocs then b else go (b + 1) in 
  max 1 (go 0)

let fresh_state prog nlocs = (* nothing is constrained yet *)
  let vars = Hashtbl.create 16 in (* (var name, location) table*)
  List.iter (fun d ->
    Hashtbl.replace vars d.name (Array.init d.width (fun _ -> fresh ()))) prog.decls;
  { pc = Array.init (pc_width nlocs) (fun _ -> fresh ()); vars } 

let lookup_in s name =
  match Hashtbl.find_opt s.vars name with
  | Some v -> v
  | None -> failwith ("undeclared variable " ^ name)

(* to assign pc == loc *)
let pc_is s loc = v_eq s.pc (create_bit_vec loc (Array.length s.pc))

(* every variable except [except] keeps its value from s to s' *)
let unchanged ?except s s' =
  Hashtbl.fold (fun name v acc ->
    if Some name = except then acc
    else g_and acc (v_eq v (lookup_in s' name)))
    s.vars true_lit

(* literal that is true iff rule holds between s and s' *)
let rule_lit halt s s' rule =
  let lookup = lookup_in s in

  match rule with
  | RSkip succ ->
    (* pc' = succ and all vars unchanged from s to s' *)
    g_and (pc_is s' succ) (unchanged s s') 

  | RAssign (x, e, succ) ->
    (* evaluate e over s with hint = width of x, then
    pc' = succ  /\  x' == e  /\  others unchanged *)
    let vx' = lookup_in s' x in
    let w = Array.length vx' in
    let ve = int_term ~lookup (Some w) e in
    g_and (pc_is s' succ) (g_and (v_eq vx' ve) (unchanged ~except:x s s'))

  | RNondet (x, succ) ->
    (* like assign, but without constraining x' *)
    g_and (pc_is s' succ) (unchanged ~except:x s s')
  | RBranch (c, t, e) ->
    (* cl = int_form ~lookup c (over s); 
       pc' = if cl then t else e  (g_mux?)  /\  all unchanged *)
    let cl = int_form ~lookup c in
    let pc_then = pc_is s' t in 
    let pc_else = pc_is s' e in
    g_and (g_mux cl pc_then pc_else) (unchanged s s')

  | RHalt ->
    (* pc' = halt, all unchanged *)
    g_and (pc_is s' halt) (unchanged s s')

let init_lit prog s =
  (* pc == 0 /\ for each decl: var == create_bit_vec d.init d.width *)
  List.fold_left 
  (fun acc d -> 
    g_and acc (v_eq (lookup_in s d.name) (create_bit_vec d.init d.width)))
  (pc_is s 0)
  prog.decls 

let trans_lit rules s s' =
  (* for each L: (pc == L) -> rule_L  ==  g_or (-(pc_is s L)) (rule_lit s s' rules.(L)) *)
  (* big_and over a mapped Array *)
  let halt = Array.length rules - 1 in 
  big_and (Array.mapi (fun lit rule -> g_or (-(pc_is s lit)) (rule_lit halt s s' rule)) rules)
  
let valid_lit halt s =
  (* pc <= halt  ==  pc < halt \/ pc == halt *)
  let h = create_bit_vec halt (Array.length s.pc) in 
  g_not (v_lt h s.pc)

(* 4. now the rolling part *)
(* until max bound* *)
type unrolling = {
  k : int;
  states : state array;        (* s_0 .. s_k *)
  loops : int array;           (* loops.(l), l = 1..k : "the path loops back at l"; index 0 unused *)
}

(* true iff s and s' agree on pc and on every variable *)
let state_eq s s' : int = 
  (* big_and of v_eq over pc and each variable *)
  (* let pc_eq = v_eq s.pc s'.pc in
  let var_eqs = Hashtbl.fold (fun name var acc -> (v_eq (lookup_in s' name) var) :: acc) s.vars [] in
  big_and (Array.of_list (pc_eq :: var_eqs)) *)
  g_and (v_eq s.pc s'.pc) (unchanged s s') (*another way to do it, since unchanged already did the vars equal part*)

let state_bits s : int list = (* returns pc and all vars from one state as bits, and its one continuous array of literals*)
  Array.to_list s.pc @ Hashtbl.fold (fun _ v acc -> Array.to_list v @ acc) s.vars []

let unroll prog rules k : unrolling =
  let nlocs = Array.length rules in
  let halt = nlocs - 1 in
  let states = Array.init (k + 1) (fun _ -> fresh_state prog nlocs) in
  let loops = Array.make (k + 1) 0 in
  (* A) init(s0): assert init_lit on states.(0) *)
  add_clause [init_lit prog states.(0)];
  (* B) T(s0,s1) & ... & T(sk-1, sk): for i = 0 .. k-1, assert trans_lit rules states.(i) states.(i+1) *)
  for i = 0 to k-1 do 
    add_clause [trans_lit rules states.(i) states.(i+1)]
  done;
  (* C) valid pc in every state, 0..k *)
  for i = 0 to k do
    add_clause [valid_lit halt states.(i)]
  done;
  (* D+E) loop selectors, at most one, linear size.
     inloop.(i) <-> l_1 \/ ... \/ l_i *)
  let inloop = Array.make (k + 1) false_lit in
  for l = 1 to k do
    loops.(l) <- fresh ();
    add_clause [-loops.(l); state_eq states.(l-1) states.(k)];
    add_clause [-loops.(l); -inloop.(l-1)];          (* no earlier selector *)
    inloop.(l) <- g_or inloop.(l-1) loops.(l)
  done;
  { k; states; loops }
  
(* 5, nnf, encoding, then check*)
let rec nnf neg f = 
  match f with 
  | AtLoc _ | Halted | LAtom _ -> if neg then LNot f else f
  | LNot g -> nnf (not neg) g
  | LAnd (a, b) -> if neg then LOr (nnf true a, nnf true b) else LAnd (nnf false a, nnf false b)
  | LOr (a, b)  -> if neg then LAnd (nnf true a, nnf true b) else LOr (nnf false a, nnf false b)
  | X g -> X (nnf neg g)
  | F g -> if neg then G (nnf true g) else F (nnf false g)
  | G g -> if neg then F (nnf true g) else G (nnf false g)
  | U (a, b) -> if neg then R (nnf true a, nnf true b) else U (nnf false a, nnf false b)
  | R (a, b) -> if neg then U (nnf true a, nnf true b) else R (nnf false a, nnf false b)

let big_or lits = Array.fold_left g_or false_lit lits

let encode u labels halt phi =
  let k = u.k in
  let memo : (ltl, int array) Hashtbl.t = Hashtbl.create 64 in
  (* value at position k+1 = value at the selected loop entry; false if no loop *)
  let wrap p =
    big_or (Array.init k (fun j -> let l = j + 1 in g_and u.loops.(l) p.(l))) in
  let const b = Array.make (k + 1) (if b then true_lit else false_lit) in
  let until va vb =
    (* backwards loop, starts FALSE at k+1 *)
    let aux = Array.make (k + 2) false_lit in
    for i = k downto 0 do aux.(i) <- g_or vb.(i) (g_and va.(i) aux.(i+1)) done;
    let r = Array.make (k + 1) false_lit in
    r.(k) <- g_or vb.(k) (g_and va.(k) (wrap aux));
    for i = k - 1 downto 0 do r.(i) <- g_or vb.(i) (g_and va.(i) r.(i+1)) done;
    r in
  let release va vb =
    (* also backwards loop but starts TRUE at k+1 *)
    let aux = Array.make (k + 2) true_lit in
    for i = k downto 0 do aux.(i) <- g_and vb.(i) (g_or va.(i) aux.(i+1)) done;
    let r = Array.make (k + 1) false_lit in
    r.(k) <- g_and vb.(k) (g_or va.(k) (wrap aux));
    for i = k - 1 downto 0 do r.(i) <- g_and vb.(i) (g_or va.(i) r.(i+1)) done;
    r in
  let rec enc f =
    match Hashtbl.find_opt memo f with
    | Some v -> v
    | None -> let v = build f in Hashtbl.add memo f v; v
  and build f =
    let pointwise fn = Array.init (k + 1) fn in
    match f with
    | AtLoc l -> pointwise (fun i -> pc_is u.states.(i) (Hashtbl.find labels l))
    | Halted  -> pointwise (fun i -> pc_is u.states.(i) halt)
    | LAtom a -> pointwise (fun i -> int_atom ~lookup:(lookup_in u.states.(i)) a)
    | LNot g  -> Array.map g_not (enc g)          (* g is an atom in NNF *)
    | LAnd (a, b) -> let va = enc a and vb = enc b in
        pointwise (fun i -> g_and va.(i) vb.(i))
    | LOr (a, b) -> let va = enc a and vb = enc b in
        pointwise (fun i -> g_or va.(i) vb.(i))
    | X g ->
        let vg = enc g in
        pointwise (fun i -> if i < k then vg.(i+1) else wrap vg)
    | U (a, b) -> until (enc a) (enc b)
    | R (a, b) -> release (enc a) (enc b)
    | F g -> until (const true) (enc g)
    | G g -> release (const false) (enc g)
  in
  (enc phi).(0)

let check prog (rules, labels, halt) props max_k =
  let pc_namer labels halt =
    let rev = Hashtbl.create 16 in
    Hashtbl.iter (fun l loc -> Hashtbl.replace rev loc l) labels;
    fun loc ->
      match Hashtbl.find_opt rev loc with
      | Some l -> l
      | None -> if loc = halt then "halt" else string_of_int loc 
  in
  let name_of = pc_namer labels halt in
  let base_clauses = !clauses and base_index = !index in
  List.iter (fun phi ->
    let not_phi = nnf true phi in 
    let rec go k =
      if k > max_k then Format.printf "LTL NO COUNTEREXAMPLE UP TO %d@\n" max_k
      else begin
        clauses := base_clauses; index := base_index;      (* fresh formula per (property, k) *)
        let u = unroll prog rules k in
        decision_vars := List.concat_map state_bits (Array.to_list u.states)
                         @ Array.to_list (Array.sub u.loops 1 u.k);
        (* the literal for "not phi holds at position 0"*)
        add_clause [encode u labels halt (not_phi)];
        (* step 6: solve and decode *)
        begin match solve !clauses with
        | None -> go (k+1)
        | Some assign ->
            let assigned = LitSet.of_list assign in
            let value bits =
              let v = ref 0 in
              Array.iteri (fun i b -> if LitSet.mem b assigned then v := !v lor (1 lsl i)) bits;
              !v
            in
            Format.printf "LTL COUNTEREXAMPLE@.";
            Array.iteri (fun i s ->
              Format.eprintf "t=%d pc=%s" i (name_of (value s.pc));
              let names = List.sort compare (Hashtbl.fold (fun n _ acc -> n :: acc) s.vars []) in
              List.iter (fun n -> Format.eprintf " %s=%d" n (value (Hashtbl.find s.vars n))) names;
              Format.eprintf "@.") u.states;
            for l = 1 to u.k do
              if LitSet.mem u.loops.(l) assigned then
                Format.eprintf "loops back to state %d@." l
            done
        end
      end
    in go 1) props (* O enunciado pede k = 1..k mas o paper considera começar em 0... :/ I'll assume because of the output trace, but that doesn't really change anything, does it?*)





(* ---------------------------------------------------------------------------------------------------------------------------------- *)
let fmt_stdout = Format.std_formatter
let fmt_stderr = Format.err_formatter
let _print_in_dec assign = 
  Hashtbl.iter (fun name bits ->
  let value = ref 0 in
  Array.iteri (fun i v ->
    if List.mem v assign then value := !value lor (1 lsl i)
  ) bits;
  Format.fprintf fmt_stderr "%s = %d\n" name !value
  ) env


let _print_in_bin assign = 
  Hashtbl.iter (fun name bits ->
    let n = Array.length bits in
    let value = ref (String.init n (fun i ->
      if List.mem bits.(n - 1 - i) assign then '1' else '0')) in
    Format.fprintf fmt_stderr "%s = %s\n" name !value
  ) env

let _print_grid assign =
  for i = 0 to 4 do
    for j = 0 to 4 do
      let bits = Hashtbl.find env (Printf.sprintf "c%d%d" i j) in
      let value = ref 0 in
      Array.iteri (fun k v -> if List.mem v assign then value := !value lor (1 lsl k)) bits;
      Format.fprintf fmt_stdout "%d " !value
    done;
    Format.fprintf fmt_stdout "@\n"
  done
      
let _run ?(print = _print_in_dec) test = 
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
      print assign
    | None -> Format.fprintf fmt_stdout "UNSAT\n" 
  end;
  Format.pp_print_flush fmt_stdout ();
  Format.pp_print_flush fmt_stderr ()


let _read_all () = 
    let buf = Buffer.create 1024 in
    (try
      while true do 
        Buffer.add_string buf (input_line stdin);
        Buffer.add_char buf '\n'
      done
    with End_of_file -> ());
    Buffer.contents buf 
  
let _main_futoshiki () =
  (*1 - parse*)
  tokenize (_read_all ());
  let _input = parse_bit_vector_expr tokens in

  (*2 - "interpret" *)
  interpret _input;
  decision_vars :=
  Hashtbl.fold (fun _ bits acc -> Array.to_list bits @ acc) env []
  |> List.sort compare;

  (*3 - solve*)
  _run !clauses

let main_a02 () = (* I've been sleep deprived. And, for the entire time, I associated A02 as the futoshiki one... But, hey, at least they're compatible! *)
  (*1 - parse*)
  tokenize (_read_all ());
  let _input = parse_bit_vector_expr tokens in

  (*2 - "interpret" *)
  interpret _input; 

  (*3 - solve*)
  _run !clauses

let read_file path =
  current_file := path;
  let ic = open_in path in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic; s

let main_a03 () = 
  tokenize ~keywords:a03_keywords (read_file Sys.argv.(1));
  let prog = parse_program () in
  check_decls prog;
  check_block prog.decls prog.body;
  let (rules, labels, halt) = compile prog in 
  tokenize ~keywords:a03_keywords (read_file Sys.argv.(2));
  let props = parse_props () in
  List.iter (check_ltl prog.decls labels) props;
  
  let k = int_of_string Sys.argv.(4) in (* because argv: prog, .while, .prop, --max-bound, k *)
  if k < 1 then failwith "--max-bound must be positive";
  check prog (rules, labels, halt) props k

let () = 
  try
    if Array.mem "--max-bound" Sys.argv then main_a03 () else main_a02 ()
  with Failure msg | Sys_error msg -> prerr_endline ("error: " ^ msg); exit 1
