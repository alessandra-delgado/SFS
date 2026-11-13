# bit_futoshiki

A small SAT-based solver for Futoshiki puzzles. Puzzles are written in a bit-vector formula language, translated to propositional logic (bit-blasting), converted to CNF (Tseytin) and solved with DPLL.

## Requirements

- OCaml >= [5.1.1]
- dune >= [3.22.1]

## Build

```sh
dune build
```

## Usage

```sh
dune exec -- bit_futoshiki <width> < <input-file>
```

- `<width>`: number of bits per cell. It must satisfy `N < 2^width` for an N\*N grid, so use `3` for 5\*5. Defaults to 16 if omitted.
- The formula is read from standard input.

### Example

```sh
dune exec -- bit_futoshiki 3 < ./in1
```

Output:

```
SAT
5 4 3 2 1
4 3 1 5 2
2 1 4 3 5
3 5 2 1 4
1 2 5 4 3
```

If the puzzle has no solution, the program prints `UNSAT`.

## Input format

One constraint group per line. 
Note that lines are implicitly joined by conjunction.

```
range(1, 5, c00, c01, ..., c44)
distinct(c00, c01, c02, c03, c04)
...
c10 = 4 ∧ c14 = 2 ∧ c22 = 4 ∧ c34 = 4
c00 > c01 ∧ c02 > c03 ∧ c03 > c04 ∧ ...
```

Cells are named `cIJ` (row I, column J, starting at 0). See [`./in1`](./in1) for the complete file.

## Project structure

```
bin/main.ml         entry point and all pipeline stages
test/futoshiki.t    tests
in1                 the used instance
```

## Limitations

- `distinct` and `range` are only accepted at the top level.