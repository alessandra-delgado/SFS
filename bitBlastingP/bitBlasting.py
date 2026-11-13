import sys
from lark import Lark, Transformer
from cnf import CNF
from gates import g_and, g_or, g_not
from bitvec import *
import dpll

def to_sets(cnf):                       # my list-of-lists  ->  your list-of-sets
    return [set(c) for c in cnf.clauses]

class Blaster(Transformer):
    def __init__(self, cnf):
        super().__init__()
        self.cnf = cnf                  # ONE shared state: counter + clauses + variable names
        self.top = []                   # literals that must hold

    # ---- helper: make two operands the same width ----
    def fit(self, a, b):
        if isinstance(a, int) and isinstance(b, int): raise ValueError("two constants: width unknown")
        if isinstance(a, int): a = const(self.cnf, a, len(b))
        if isinstance(b, int): b = const(self.cnf, b, len(a))
        return a, b

    # ---- leaves: this is where "a string becomes variables" ----
    def var(self, c):
        name = str(c[0])
        if name not in self.cnf.names:
            raise ValueError(f"{name} was not declared, write {name}[width]")
        return self.cnf.names[name]                     # the LIST of its SAT variables
    def const(self, c):  return int(c[0])
    def decl(self, c):
        self.cnf.declare(str(c[0]), int(c[1]))          # x[3] -> 3 fresh SAT variables
        return self.cnf.true                            # a declaration is a trivially-true fact

    # ---- term operators: bit-wise gates / adders ----
    def bnot(self, c):   v = c[0]; return bv_not(self.cnf, v)
    def band(self, c):   a, b = self.fit(*c); return bv_and(self.cnf, a, b)
    def bor(self, c):    a, b = self.fit(*c); return bv_or(self.cnf, a, b)
    def bxor(self, c):   a, b = self.fit(*c); return bv_xor(self.cnf, a, b)
    def add(self, c):    a, b = self.fit(*c); return bv_add(self.cnf, a, b)
    def sub(self, c):    a, b = self.fit(*c); return bv_sub(self.cnf, a, b)

    # ---- relations: vectors in, ONE literal out ----
    def eq(self, c):     a, b = self.fit(*c); return bv_eq(self.cnf, a, b)
    def lt(self, c):     a, b = self.fit(*c); return bv_lt(self.cnf, a, b)
    def gt(self, c):     a, b = self.fit(*c); return bv_lt(self.cnf, b, a)

    # ---- boolean connectives ----
    def and_(self, c):   return g_and(self.cnf, c[0], c[1])
    def or_(self, c):    return g_or(self.cnf, c[0], c[1])
    def not_(self, c):   return -c[0]
    def start(self, c):  self.cnf.add([c[0]]); return c[0]   # assert the whole formula

def compile_formula(text):
    parser = Lark(open("grammar.lark").read(), start="start")   # Earley: handles ( ) ambiguity
    tree = parser.parse(text)
    cnf = CNF()
    # Pre-pass: declare every x[w] first, so declaration order in the text doesn't matter.
    for d in tree.find_data("decl"):
        cnf.declare(str(d.children[0]), int(d.children[1]))
    Blaster(cnf).transform(tree)
    return cnf

def decode(cnf, assignment):
    return {n: sum(1 << i for i, l in enumerate(bits)
                   if assignment.get(abs(l), False) == (l > 0))      # unconstrained -> False
            for n, bits in cnf.names.items()}

if __name__ == "__main__":
    text = sys.argv[1] if len(sys.argv) > 1 else "x[4] and y[4] and x + y = 10 and x < y"
    cnf = compile_formula(text)
    print(f"{cnf.nvars} SAT variables, {len(cnf.clauses)} clauses")
    print("variable map:", cnf.names)
    result = dpll.solve(to_sets(cnf))
    print("UNSAT" if result is None else decode(cnf, result))