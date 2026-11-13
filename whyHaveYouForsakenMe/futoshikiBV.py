#!/usr/bin/env python3
# Exact Python replica of the OCaml bit-vector -> CNF -> DPLL program.
#
# Usage:  python3 bv_solver.py [width] < input.txt        (width defaults to 16)
#
# Notes on fidelity:
#  * OCaml strings are BYTES, so stdin is read as bytes and decoded as latin-1
#    (1 byte = 1 char). That way '\194' == '\xc2', etc. and the UTF-8 symbols
#    (¬ ∧ ∨ · ⊕) are matched byte-by-byte exactly like the OCaml tokenizer.
#  * OCaml evaluates function arguments / tuple components RIGHT-TO-LEFT.
#    That changes the order in which fresh variables get created (and therefore
#    which solution DPLL finds), so every place where that matters is written
#    explicitly in the same order (see g_mux, full_adder, int_form, assert_form).
#  * OCaml Sets are ordered. ClauseSet.choose == min_elt, and sets compare
#    lexicographically on their sorted elements, replicated with _clause_key.

import sys
import threading
from dataclasses import dataclass
from functools import reduce
import time

# let width = try int_of_string Sys.argv.(1) with _ -> 16
try:
    width = int(sys.argv[1])
except Exception:
    width = 16


class Failure(Exception):
    """OCaml's Failure exception (raised by failwith)."""


def failwith(msg):
    raise Failure(msg)


# ---------------------------------------------------------------------------
# module Lit / LitSet / ClauseSet
#   LitSet    = Set of int            -> frozenset of ints
#   ClauseSet = Set of LitSet         -> set of frozensets
# ---------------------------------------------------------------------------

def _clause_key(c):
    # LitSet.compare: lexicographic on the ascending element list,
    # a proper prefix is smaller.  tuple comparison does exactly this.
    return tuple(sorted(c))


def simplify_formula(formula, lit):
    ignore_sat = {c for c in formula if lit not in c}
    remove_lit = {c.difference((-lit,)) for c in ignore_sat}
    return remove_lit


def simplify_many(formula, lits):
    return {
        frozenset(l for l in c if -l not in lits)
        for c in formula
        if c.isdisjoint(lits)
    }


def propagate_unit(formula, assignments):
    # tail-recursive in OCaml (so it runs as a loop there); written as a loop here
    while True:
        units = frozenset()
        for c in formula:
            if len(c) == 1:
                units = units | c
        if len(units) == 0:
            return (formula, assignments)
        elif any(-l in units for l in units):
            return ({frozenset()}, assignments)  # conflict
        else:
            formula = simplify_many(formula, units)
            assignments = sorted(units) + assignments  # LitSet.elements units @ assignments


# (* commented out because might be useful in the future again *)
# def eliminate_pure(formula, assignments):
#     def all_literals(formula):
#         return frozenset().union(*formula)
#     def pure_literals(formula):
#         all_ = all_literals(formula)
#         return frozenset(l for l in all_ if -l not in all_)
#     pures = pure_literals(formula)
#     f, assign = formula, assignments
#     for lit in sorted(pures):
#         f, assign = simplify_formula(f, lit), [lit] + assign
#     return (f, assign)


decision_vars = []  # let decision_vars : int list ref = ref []


def choose_literal(formula):
    all_ = frozenset()
    for c in formula:
        all_ = all_ | c
    for v in decision_vars:  # List.find_opt
        if v in all_ or -v in all_:
            return v
    # so sobram gates: qualquer um serve
    # LitSet.min_elt (ClauseSet.choose formula); ClauseSet.choose = min_elt
    chosen = min(formula, key=_clause_key)
    return min(chosen)


def dpll(formula, assignments):
    f, assign = propagate_unit(formula, assignments)
    if len(f) == 0:
        return assign
    elif any(len(c) == 0 for c in f):
        return None
    else:
        lit = choose_literal(f)
        result = dpll(simplify_formula(f, lit), [lit] + assign)
        if result is not None:
            return result
        return dpll(simplify_formula(f, -lit), [-lit] + assign)


def solve(f):
    return dpll(f, [])


def clause(lits):
    return frozenset(lits)


def formula(clauses):
    return set(clauses)


# `i dont know where to leave the new stuff yet ------------------------------

# 1. Bit-blasting: Convert bit-vector expressions into Boolean expressions,
#    introducing one Boolean variable for each bit.
# 2. SAT solving: Convert the Boolean expression into CNF and solve it using DPLL.

# 1- bit vector ast
# formula: formula ^ formula | formula v formula | ¬formula | (formula) | atom

@dataclass
class For_or:
    f1: object
    f2: object

@dataclass
class For_and:
    f1: object
    f2: object

@dataclass
class For_not:
    f: object

@dataclass
class For_atom:
    a: object

@dataclass
class For_distinct:
    ts: list

@dataclass
class For_range:
    lo: int
    hi: int
    ts: list

# atom: term rel term | term[constant]
@dataclass
class At_rel:
    t1: object
    r: str
    t2: object

@dataclass
class At_index:
    t: object
    n: int

# rel: = | < | >
Rel_eq = "Rel_eq"
Rel_lt = "Rel_lt"
Rel_gt = "Rel_gt"

# term: term op term | identifier | ~ term | constant
@dataclass
class Term_op:
    t1: object
    o: str
    t2: object

@dataclass
class Term_var:
    s: str

@dataclass
class Term_neg:
    t: object

@dataclass
class Term_const:
    c: int

# op: & | | | xor | + | - | * | / | >> | <<
Op_and = "Op_and"
Op_or = "Op_or"
Op_xor = "Op_xor"
Op_add = "Op_add"
Op_sub = "Op_sub"
Op_mul = "Op_mul"
Op_div = "Op_div"
Op_shiftl = "Op_shiftl"
Op_shiftr = "Op_shiftr"

# 2- tokens and tokenizer
# constant tokens are plain strings, TINT / TIDENT carry a payload (tuple)
TLBRACK = "TLBRACK"
TRBRACK = "TRBRACK"
TTRUE = "TTRUE"
TFALSE = "TFALSE"
TNOT = "TNOT"
TAND = "TAND"
TOR = "TOR"
TSHR = "TSHR"
TSHL = "TSHL"
TTILDE = "TTILDE"
TLAND = "TLAND"
TLOR = "TLOR"
TLXOR = "TLXOR"
TADD = "TADD"
TSUB = "TSUB"
TMUL = "TMUL"
TDIV = "TDIV"
TEQ = "TEQ"
TLT = "TLT"
TGT = "TGT"
TLPAREN = "TLPAREN"
TRPAREN = "TRPAREN"
TNEWLINE = "TNEWLINE"
TEOF = "TEOF"
TCOMMA = "TCOMMA"

def TINT(n):
    return ("TINT", n)

def TIDENT(s):
    return ("TIDENT", s)


def tokenize(s):
    n = len(s)
    pos = 0
    tokens = []  # OCaml conses then List.rev's; appending is equivalent
    is_digit = lambda c: '0' <= c <= '9'
    is_alpha = lambda c: ('a' <= c <= 'z') or ('A' <= c <= 'Z')
    is_alphanumeric = lambda c: is_alpha(c) or is_digit(c)
    while pos < n:
        # 1 - get current char
        c = s[pos]

        # 2 - map to token
        if c in (' ', '\n', '\t', '\r'):
            pass
        # formulas
        elif c == '\xc2' and pos + 1 < n and s[pos + 1] == '\xac':  # ¬  ('\194' '\172')
            tokens.append(TNOT); pos = pos + 1
        elif c == '\xe2' and pos + 2 < n and s[pos + 1] == '\x88' and s[pos + 2] == '\xa7':  # ∧
            tokens.append(TAND); pos = pos + 2
        elif c == '\xe2' and pos + 2 < n and s[pos + 1] == '\x88' and s[pos + 2] == '\xa8':  # ∨
            tokens.append(TOR); pos = pos + 2
        elif c == '(':
            tokens.append(TLPAREN)
        elif c == ')':
            tokens.append(TRPAREN)
        # rel
        elif c == '=':
            tokens.append(TEQ)
        elif c == '>' and pos + 1 < n and s[pos + 1] == '>':
            tokens.append(TSHR); pos += 1
        elif c == '>':
            tokens.append(TGT)
        elif c == '<' and pos + 1 < n and s[pos + 1] == '<':
            tokens.append(TSHL); pos += 1
        elif c == '<':
            tokens.append(TLT)
        # terms
        elif c == '~':
            tokens.append(TTILDE)
        elif c == '&':
            tokens.append(TLAND)
        elif c == '|':
            tokens.append(TLOR)
        elif c == '+':
            tokens.append(TADD)
        elif c == '-':
            tokens.append(TSUB)
        elif c == ',':
            tokens.append(TCOMMA)
        elif c == '\xc2' and pos + 1 < n and s[pos + 1] == '\xb7':  # ·  ('\194' '\183')
            tokens.append(TMUL); pos += 1
        elif c == '/':
            tokens.append(TDIV)
        elif c == '\xe2' and pos + 2 < n and s[pos + 1] == '\x8a' and s[pos + 2] == '\x95':  # ⊕
            tokens.append(TLXOR); pos = pos + 2
        elif c == '[':
            tokens.append(TLBRACK)
        elif c == ']':
            tokens.append(TRBRACK)
        elif is_alpha(c):
            # alpha char:
            start = pos
            while pos < n and is_alphanumeric(s[pos]):
                pos += 1
            tokens.append(TIDENT(s[start:pos]))
            pos -= 1  # so that we only increment once in the end
        elif is_digit(c):
            # digit
            start = pos
            while pos < n and is_digit(s[pos]):
                pos += 1
            tokens.append(TINT(int(s[start:pos])))
            pos -= 1  # so that we only increment once in the end
        else:
            failwith("unexpected char '%s' at pos %d" % (c, pos))
        # 3 - increment position
        pos += 1
    return tokens + [TEOF]


def parse_bit_vector_expr(tokens):
    # OCaml keeps `tokens` as a ref to an immutable list (advance = drop head,
    # backtrack = restore the old list). Here: a list plus an index in p[0].
    p = [0]

    # peek the next token, returns that same token
    def peek():
        return tokens[p[0]] if p[0] < len(tokens) else TEOF

    # remove head token
    def advance():
        if p[0] < len(tokens):
            p[0] += 1

    # expect the next token to be t: if this happens, then advance
    def expect(t):
        if peek() == t:
            advance()
        else:
            failwith("parse error: unexpected token")

    def peek_int():
        t = peek()
        if isinstance(t, tuple) and t[0] == "TINT":
            return t[1]
        return None

    # precedence ... follows the ast order for the most part
    def parse_formula():
        lhs = parse_and_formula()
        while peek() == TOR:
            advance()
            rhs = parse_and_formula()
            lhs = For_or(lhs, rhs)
        return lhs

    def parse_and_formula():
        lhs = parse_not_formula()
        while peek() == TAND:
            advance()
            rhs = parse_not_formula()
            lhs = For_and(lhs, rhs)
        return lhs

    def parse_not_formula():
        if peek() == TNOT:
            advance()
            return For_not(parse_not_formula())
        return parse_formula_atom()

    def parse_formula_atom():
        t = peek()
        if t == TLPAREN:
            stash = p[0]
            try:
                advance()
                f = parse_formula()
                expect(TRPAREN)
                return f
            except Failure:
                p[0] = stash
                return parse_atom()  # pretend that nothing happened
        elif t == TIDENT("distinct"):
            advance(); expect(TLPAREN)
            ts = [parse_or()]
            while peek() == TCOMMA:
                advance()
                ts = [parse_or()] + ts
            expect(TRPAREN)
            return For_distinct(list(reversed(ts)))
        elif t == TIDENT("range"):
            advance(); expect(TLPAREN)

            def num():
                n = peek_int()
                if n is None:
                    failwith("expected constant")
                advance()
                return n

            lo = num(); expect(TCOMMA)
            hi = num()
            ts = []
            while peek() == TCOMMA:
                advance()
                ts = [parse_or()] + ts
            expect(TRPAREN)
            return For_range(lo, hi, list(reversed(ts)))
        else:
            return parse_atom()

    def parse_atom():
        lhs = parse_or()
        t = peek()
        if t == TLBRACK:
            advance()
            n = peek_int()
            if n is None:
                failwith("expected constant")
            advance()
            expect(TRBRACK)
            return For_atom(At_index(lhs, n))
        elif t == TLT:
            advance(); rhs = parse_or(); return For_atom(At_rel(lhs, Rel_lt, rhs))
        elif t == TGT:
            advance(); rhs = parse_or(); return For_atom(At_rel(lhs, Rel_gt, rhs))
        elif t == TEQ:
            advance(); rhs = parse_or(); return For_atom(At_rel(lhs, Rel_eq, rhs))
        else:
            failwith("expected relation")

    # some of this is quite repetitive vvv
    def parse_or():
        lhs = parse_xor()
        while peek() == TLOR:
            advance(); rhs = parse_xor()
            lhs = Term_op(lhs, Op_or, rhs)
        return lhs

    def parse_xor():
        lhs = parse_and()
        while peek() == TLXOR:
            advance()
            rhs = parse_and()
            lhs = Term_op(lhs, Op_xor, rhs)
        return lhs

    def parse_and():
        lhs = parse_shift()
        while peek() == TLAND:
            advance()
            rhs = parse_shift()
            lhs = Term_op(lhs, Op_and, rhs)
        return lhs

    def parse_shift():
        lhs = parse_add()
        while peek() == TSHL or peek() == TSHR:
            op = Op_shiftl if peek() == TSHL else Op_shiftr
            advance()
            rhs = parse_add()
            lhs = Term_op(lhs, op, rhs)
        return lhs

    def parse_add():
        lhs = parse_mul()
        while peek() == TADD or peek() == TSUB:
            op = Op_add if peek() == TADD else Op_sub
            advance()
            rhs = parse_mul()
            lhs = Term_op(lhs, op, rhs)
        return lhs

    def parse_mul():
        lhs = parse_unary()
        while peek() == TMUL or peek() == TDIV:
            op = Op_mul if peek() == TMUL else Op_div
            advance()
            rhs = parse_unary()
            lhs = Term_op(lhs, op, rhs)
        return lhs

    def parse_unary():
        if peek() == TTILDE:
            advance()
            return Term_neg(parse_unary())
        return parse_tatom()

    def parse_tatom():
        t = peek()
        if isinstance(t, tuple) and t[0] == "TINT":
            advance(); return Term_const(t[1])
        elif isinstance(t, tuple) and t[0] == "TIDENT":
            advance(); return Term_var(t[1])
        elif t == TLPAREN:
            advance()
            e = parse_or()
            # expect there to be a right parenthesis to match the left one
            expect(TRPAREN)
            return e
        else:
            failwith("parse error: expected term")

    def top():
        f = parse_formula()
        if peek() == TEOF:
            return f
        return For_and(f, top())

    f = top()
    expect(TEOF)
    return f


# environment for the variables  k,v = (NAME, BOOL VECTOR)
env = {}
index = 0
clauses = set()

# some helpers
def fresh():  # create fresh var
    global index
    index += 1
    return index


def add_clause(lits):  # add the new clauses
    clauses.add(frozenset(lits))


def _make_true_lit():
    v = fresh()
    add_clause([v])
    return v

true_lit = _make_true_lit()  # unit clause. constant true variable
false_lit = -true_lit


# Tseytin_transformation - https://en.wikipedia.org/wiki/Tseytin_transformation
def g_not(a):
    return -a


# these are pretty much the truth tables. xor and xnor are literally bruteforcing.
def g_and(a, b):
    g = fresh()
    add_clause([-g, a])        # g -> a
    add_clause([-g, b])        # g -> b
    add_clause([-a, -b, g])    # a ^ b -> g
    return g


def g_or(a, b):
    g = fresh()
    add_clause([g, -a])        # a -> g
    add_clause([g, -b])        # b -> g
    add_clause([-g, a, b])     # g -> a v b
    return g


def g_xor(a, b):
    g = fresh()
    add_clause([-a, -b, -g])
    add_clause([a, b, -g])
    add_clause([a, -b, g])
    add_clause([-a, b, g])
    return g


def g_xnor(a, b):
    g = fresh()
    add_clause([-a, -b, g])
    add_clause([a, b, g])
    add_clause([a, -b, -g])
    add_clause([-a, b, -g])
    return g


def big_and(lits):
    return reduce(g_and, lits, true_lit)  # Array.fold_left g_and true_lit lits


def create_bit_vec(c, w):  # write a constant c as a bit vector
    if c < 0 or (w < 62 and c >= (1 << w)):
        failwith("constant does not fit in width")  # max for ocaml int is 63 bits
    return [true_lit if ((c >> i) & 1) == 1 else false_lit for i in range(w)]


def check_same_width(v1, v2):
    if len(v1) != len(v2):
        failwith("width mismatch")


# d -> a xor b (2 clauses)
def g_xor_pos(a, b):
    d = fresh()
    add_clause([-d, a, b])
    add_clause([-d, -a, -b])
    return d


# v1 <> v2, assert: at least on bit differs
def assert_neq(v1, v2):
    check_same_width(v1, v2)
    add_clause([g_xor_pos(a, b) for a, b in zip(v1, v2)])


def v_eq(v1, v2):
    check_same_width(v1, v2)
    return big_and([g_xnor(a, b) for a, b in zip(v1, v2)])


def v_lt(v1, v2):
    # checking from the least significant bit to the most significant bit
    check_same_width(v1, v2)
    r = false_lit  # flag: is the low part of v1 lower than the low part of v2
    for i, a in enumerate(v1):
        b = v2[i]
        # two ways to tell if v1 < v2
        # a) a < b : true only when b = 1 and a = 0 :  -a ^ b
        #     a | b | (b -> a) | ~(b -> a)
        #     0 | 0 |    1     |    0
        #     0 | 1 |    0     |    1
        #     1 | 0 |    1     |    0
        #     1 | 1 |    1     |    0
        a_lt_b = g_and(-a, b)
        # b) the other way is if we have a tie: a = b, then look at r
        a_tie_b = g_and(g_xnor(a, b), r)
        r = g_or(a_lt_b, a_tie_b)
    return r


# multiplexer as a gate : if s then a else b
def g_mux(s, a, b):
    # OCaml: g_or (g_and s a) (g_and (-s) b)  -> arguments evaluated right-to-left
    t2 = g_and(-s, b)
    t1 = g_and(s, a)
    return g_or(t1, t2)


# full adder : adding 2 bits and the carry in
def full_adder(a, b, c):
    x = g_xor(a, b)
    # OCaml: (g_xor x c, g_or (g_and a b) (g_and x c)) -> tuple built right-to-left
    t2 = g_and(x, c)
    t1 = g_and(a, b)
    carry = g_or(t1, t2)
    s = g_xor(x, c)
    return (s, carry)


# ripple : sum mod 2^width, carry out
def v_add_carry(v1, v2, carry_in):
    w = len(v1)  # v_div calls v_sub, which calls this one, with WIDTH + 1 BITS
    sum_ = [false_lit] * w
    carry = carry_in
    for i in range(w):
        (si, ci) = full_adder(v1[i], v2[i], carry)
        sum_[i] = si
        carry = ci  # propagate the carry
    return (sum_, carry)


def v_add(a, b):
    return v_add_carry(a, b, false_lit)[0]


def v_sub(a, b):
    return v_add_carry(a, [g_not(x) for x in b], true_lit)[0]  # a + -b + 1


# shift left by a fixed k
def shift_const(left, v, k):
    def f(i):
        j = i - k if left else i + k
        return v[j] if (j >= 0 and j < width) else false_lit
    return [f(i) for i in range(width)]


def v_mul(a, b):
    acc = [false_lit] * width
    # shift and add: kind of like when you do it on paper?
    for i in range(width):
        pp = [g_and(x, b[i]) for x in shift_const(True, a, i)]
        acc = v_add(acc, pp)
    return acc


# shifts by a variable amount, either left or right
def v_shift(left, vec, amount):
    res = vec
    overflow = false_lit
    for k, s in enumerate(amount):
        if (1 << k) < width:
            shifted = shift_const(left, res, 1 << k)
            res = [g_mux(s, x, y) for x, y in zip(shifted, res)]
        else:
            overflow = g_or(overflow, s)
    return [g_and(-overflow, r) for r in res]


# textbook long div
def v_div(a, b):
    b_ = list(b) + [false_lit]
    result = [false_lit] * (width + 1)  # one more bit
    quocient = [false_lit] * width
    for i in range(width - 1, -1, -1):
        sh = [a[i]] + result[0:width]
        gt_or_eq = g_not(v_lt(sh, b_))
        quocient[i] = gt_or_eq
        # OCaml: Array.map2 (g_mux gt_or_eq) (v_sub sh b') sh  -> v_sub is evaluated first
        diff = v_sub(sh, b_)
        result = [g_mux(gt_or_eq, x, y) for x, y in zip(diff, sh)]
    return quocient


def interpret(ast):
    # disabled but could be useful in the future again
    # (width_of / pair_width helpers, to predetermine the width of vectors)

    def int_atom(a):
        if isinstance(a, At_index):
            v = int_term(width, a.t)
            if a.n < 0 or a.n >= width:
                failwith("bit index out of range")
            return v[a.n]
        else:  # At_rel
            # t1 or t2 could be constants or variables though...
            v1 = int_term(width, a.t1)
            v2 = int_term(width, a.t2)
            if a.r == Rel_eq:
                return v_eq(v1, v2)
            elif a.r == Rel_lt:
                return v_lt(v1, v2)
            else:  # Rel_gt
                return v_lt(v2, v1)

    def int_term(hint, ast):  # returns arrays of literals; hint is None or an int
        if isinstance(ast, Term_var):
            v = env.get(ast.s)
            if v is not None:
                return v
            # create a new one..
            vec = [fresh() for _ in range(width)]
            env[ast.s] = vec
            return vec
        elif isinstance(ast, Term_neg):
            return [g_not(x) for x in int_term(hint, ast.t)]
        elif isinstance(ast, Term_const):
            if hint is None:
                failwith("expected Some hint on the vector size")
            return create_bit_vec(ast.c, hint)
        else:  # Term_op   (t1 and t2 could also be variables)
            v1 = int_term(hint, ast.t1)
            v2 = int_term(hint, ast.t2)
            check_same_width(v1, v2)
            o = ast.o
            if o == Op_and:
                return [g_and(a, b) for a, b in zip(v1, v2)]
            elif o == Op_or:
                return [g_or(a, b) for a, b in zip(v1, v2)]
            elif o == Op_xor:
                return [g_xor(a, b) for a, b in zip(v1, v2)]
            elif o == Op_add:
                return v_add(v1, v2)
            elif o == Op_sub:
                return v_sub(v1, v2)
            elif o == Op_mul:
                return v_mul(v1, v2)
            elif o == Op_div:
                return v_div(v1, v2)
            elif o == Op_shiftl:
                return v_shift(True, v1, v2)
            else:  # Op_shiftr
                return v_shift(False, v1, v2)

    def int_form(ast):
        if isinstance(ast, For_or):
            b = int_form(ast.f2)   # right-to-left, like OCaml
            a = int_form(ast.f1)
            return g_or(a, b)
        elif isinstance(ast, For_and):
            b = int_form(ast.f2)
            a = int_form(ast.f1)
            return g_and(a, b)
        elif isinstance(ast, For_not):
            return g_not(int_form(ast.f))
        elif isinstance(ast, For_atom):
            return int_atom(ast.a)
        else:  # For_distinct | For_range
            failwith("distinct/range are only supported at top level")

    def assert_form(ast):
        if isinstance(ast, For_and):
            assert_form(ast.f1)
            assert_form(ast.f2)
        elif isinstance(ast, For_distinct):
            vs = [int_term(width, t) for t in ast.ts]
            n = len(vs)
            for p in range(0, n):
                for q in range(p + 1, n):
                    assert_neq(vs[p], vs[q])
        elif isinstance(ast, For_range):
            lo, hi = ast.lo, ast.hi
            for t in ast.ts:
                v = int_term(width, t)
                # proíbe cada valor fora de [lo,hi]: 1 cláusula por valor, 0 gates
                for x in range(0, (1 << width)):
                    if x < lo or x > hi:
                        add_clause([(-v[k] if ((x >> k) & 1) == 1 else v[k])
                                    for k in range(width)])
        elif (isinstance(ast, For_atom) and isinstance(ast.a, At_rel)
              and ast.a.r == Rel_eq):
            t1, t2 = ast.a.t1, ast.a.t2
            v1 = int_term(width, t1)
            v2 = int_term(width, t2)  # `let ... and ...` is evaluated left to right
            if len(v1) != len(v2):
                raise ValueError("Array.iter2: arrays must have the same length")
            for a, b in zip(v1, v2):
                add_clause([-a, b])
                add_clause([a, -b])
        elif (isinstance(ast, For_not) and isinstance(ast.f, For_atom)
              and isinstance(ast.f.a, At_rel) and ast.f.a.r == Rel_eq):
            t1, t2 = ast.f.a.t1, ast.f.a.t2
            # OCaml: assert_neq (int_term .. t1) (int_term .. t2) -> args right-to-left
            v2 = int_term(width, t2)
            v1 = int_term(width, t1)
            assert_neq(v1, v2)
        else:
            add_clause([int_form(ast)])

    assert_form(ast)  # encodes what is required to be true
    # add_clause [int_form ast]  -- no we cannot -- removed it because its no longer needed


def _run(test):
    fmt_stdout = sys.stdout
    fmt_stderr = sys.stderr
    result = solve(test)
    if result is not None:
        assign = result
        # the individual variables become unreadable for me at some point
        fmt_stdout.write("SAT\n")

        def _print_in_dec():
            for name, bits in env.items():
                value = 0
                for i, v in enumerate(bits):
                    if v in assign:
                        value = value | (1 << i)
                fmt_stderr.write("%s = %d\n" % (name, value))

        def _print_in_bin():
            for name, bits in env.items():
                n = len(bits)
                value = "".join('1' if bits[n - 1 - i] in assign else '0'
                                for i in range(n))
                fmt_stderr.write("%s = %s\n" % (name, value))

        def _print_grid():
            for i in range(0, 5):
                for j in range(0, 5):
                    bits = env["c%d%d" % (i, j)]  # Hashtbl.find -> KeyError (Not_found)
                    value = 0
                    for k, v in enumerate(bits):
                        if v in assign:
                            value = value | (1 << k)
                    fmt_stdout.write("%d " % value)
                fmt_stdout.write("\n")

        _print_grid()
        # _print_in_bin ()  ;  _print_in_dec ()
    else:
        fmt_stdout.write("UNSAT\n")
    fmt_stdout.flush()
    fmt_stderr.flush()


def main():
    global decision_vars

    def _read_all():  # input_line strips '\n', then '\n' is re-added
        buf = []
        while True:
            line = sys.stdin.buffer.readline()
            if line == b"":
                break
            if line.endswith(b"\n"):
                line = line[:-1]
            buf.append(line)
            buf.append(b"\n")
        return b"".join(buf).decode("latin-1")  # 1 byte = 1 char, like OCaml

    # 1 - parse
    _input = parse_bit_vector_expr(tokenize(_read_all()))

    # 2 - "interpret"
    interpret(_input)
    decision_vars = sorted(bit for bits in env.values() for bit in bits)

    # 3 - solve
    start = time.perf_counter()
    _run(clauses)
    end = time.perf_counter()

    print(f"Time taken: {end - start:.6f} seconds", file=sys.stderr)


_exit_code = [0]


def _guarded_main():
    try:
        main()
    except Failure as e:
        sys.stdout.flush()
        sys.stderr.write('Fatal error: exception Failure("%s")\n' % e)
        _exit_code[0] = 2


if __name__ == "__main__":
    # OCaml has a big stack; give Python one too (dpll / parser recursion)
    sys.setrecursionlimit(1_000_000)
    threading.stack_size(512 * 1024 * 1024)
    t = threading.Thread(target=_guarded_main)
    t.start()
    t.join()
    sys.exit(_exit_code[0])