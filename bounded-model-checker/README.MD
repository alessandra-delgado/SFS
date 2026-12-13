# μChecker: Another Bounded Model Checker

μChecker is a bounded model checker for programs in a small `While` language, with properties written in LTL. The program and the negated property are unrolled up to a depth `K`, encoded in CNF following Latvala, Biere, Heljanko and Junttila, *Simple Bounded LTL Model Checking* (FMCAD 2004), and solved with a DPLL SAT solver. Everything lives in `bin/main.ml`.

> The same file still contains the bit-vector Futoshiki solver the SAT core that were built in previous assignments. It runs only when `--max-bound` is absent (`dune exec -- bounded-model-checker <width> < input`) and is not covered here.

## Requirements

- OCaml >= 5.1.1
- dune >= 3.22.1

## Build

```sh
dune build
```

## Usage

```sh
dune exec -- bounded-model-checker <file.while> <file.prop> --max-bound <K>
```

- `--max-bound` must be the third argument and `K` the fourth. `K` must be positive.
- For each property in `<file.prop>`, in order, depths `1..K` are tried until a counterexample is found.
- **stdout**, one line per property:
  - `LTL COUNTEREXAMPLE`: a violating execution was found.
  - `LTL NO COUNTEREXAMPLE UP TO K`: no violation within the bound (not a proof).
- **stderr**, after each counterexample: the trace, one line per state (`t=<i> pc=<label|halt|n> x=<v> ...`), plus `loops back to state <l>` when the path is a lasso.
- Errors (parse errors, unknown labels or variables, duplicate variables, constants that do not fit, `K < 1`) print `error: <message>` to stderr and exit with status 1.

### Example

```sh
dune exec -- bounded-model-checker in1.while in1.prop --max-bound 8 2>/dev/null
```

```
LTL COUNTEREXAMPLE
LTL COUNTEREXAMPLE
LTL NO COUNTEREXAMPLE UP TO 8
LTL NO COUNTEREXAMPLE UP TO 8
LTL NO COUNTEREXAMPLE UP TO 8
LTL COUNTEREXAMPLE
LTL NO COUNTEREXAMPLE UP TO 8
LTL NO COUNTEREXAMPLE UP TO 8
```

Drop `2>/dev/null` to see the traces.

## Input formats

### While programs (`.while`)

```
var x : 3 = 0;            declarations: name, width in bits, initial value
var c : 1 = 0;
begin
  loop: while x < 3 do    every statement may have an optional label
    c := nondet();        unconstrained value
    if c = 0 then x := x + 1 else skip end
  end
end
```

- Statements: `skip`, `x := expr`, `x := nondet()`, `if cond then block else block end`, `while cond do block end`, separated by `;`. The `else` branch is mandatory.
- Each variable has its own width, and arithmetic wraps around modulo `2^width`.
- Expressions: `+ - · / << >> & | ⊕ ~`, constants, variables and parentheses. **Multiplication is `·`, not `*`.**
- Conditions: `=`, `<`, `>` between expressions, combined with `not`/`¬`, `and`/`∧` and `∨` (there is no `or` keyword).
- On `if` and `while`, the label names the condition check.

### Properties (`.prop`)

```
check LTL G (x < 3);
check LTL G F at(increment);
check LTL (x < 3) U halted;
```

- Atoms: `at(label)`, `halted`, and comparisons between expressions.
- Operators: `not`, `and`, `X`, `F`, `G`, `U`. Binary operators associate to the left.
- Before any solving, every property is checked against the program: variables must be declared, labels must exist, and constants must fit the width of the variable they are compared with.


## Project structure

```
bin/main.ml                              entry point and all pipeline stages
test/dune                                cram test setup
test/bounded-model-checker.t             tests (in1, reachability, int_factor)
test/*.while, *.prop                     test programs and properties
```

## Tests

```sh
dune test
```

`test/bounded-model-checker.t` runs the checker on `in1`, `reachability` and `int_factor` and compares stdout line by line (stderr traces are discarded). After a deliberate change of behaviour, run `dune promote` to accept the new output.

## Limitations

- The solver is plain DPLL (no clause learning), so large bounds get slow: `reachability` with `K=12` takes about 10 s.
- `NO COUNTEREXAMPLE UP TO K` only rules out violations within `K` steps. With a small `K` a property can look valid when it is not (`in1` with `K=5` vs `K=8`).
- `--max-bound` must be the third argument, followed by `K`.
- `R` (release) is used internally but cannot be written in `.prop`.