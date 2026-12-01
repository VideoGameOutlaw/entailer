# Entailer

Entailer is an SMT solver in dependency-free C++20 that evaluates every model before it answers `sat` and can write a proof of every `unsat` for a separate checker.

[Open the live demo](https://videogameoutlaw.github.io/entailer/)

![A wax seal beside a short derivation that ends in a contradiction](docs/banner.svg)

> Built by Claude Opus 5.5, published as an experiment.

## Features

- SMT-LIB 2.6 input with located errors: `define-fun`, `let`, `match`, datatypes, scopes, `check-sat-assuming`, models, values, unsat cores (minimal on request), proofs, `reset`, interactive mode.
- Theories: equality with uninterpreted functions, linear integer and real arithmetic, extensional arrays, bit-vectors, algebraic datatypes, IEEE floating point (any format up to 15 exponent bits, all five rounding modes), a bounded string theory with regular expressions, quantifiers, and products by incremental linearisation.
- Optimisation: lexicographic `minimize`/`maximize` and weighted `assert-soft`.
- Constrained Horn clauses with `(set-logic HORN)`.
- `entailer-check`, a proof checker that shares no decision procedure with the solver.
- A web page with a separate small solver in TypeScript: congruence classes merging, simplex with bound conflicts, implication graphs with the first-UIP cut, an e-graph, and an explorer that re-checks recorded proofs.

## Build and run

```sh
cmake -S . -B build && cmake --build build -j 4      # or: sh scripts/build.sh
build/entailer examples/peephole.smt2
build/entailer --proof out.proof examples/peephole.smt2
build/entailer-check examples/peephole.smt2 out.proof
build/entailer --interactive
```

```
$ cat core.smt2
(set-option :minimal-unsat-cores true)
(declare-const x Int)
(assert (! (> x 3) :named low))
(assert (! (< x 9) :named high))
(assert (! (= (* 2 x) 7) :named half))
(check-sat)
(get-unsat-core)
$ build/entailer core.smt2
unsat
(half)
```

Options: `--timeout MS` per check, `--proof FILE`, `--proofs`, `--no-rewrite`, `--stats`, `--interactive`. The exit status is 1 when a command was rejected. `examples/` holds verification conditions, a job shop, sudoku, a protocol invariant, peephole rewrites, floating-point puzzles, regex questions and Horn clauses.

## How it works

Formulas become clauses over theory atoms and a CDCL search assigns them. Congruence closure and simplex run during the search; both explain their conflicts with exact premises (proof-forest paths, Farkas multipliers). When every atom has a value, the remaining theories add lemmas on demand: branches, cuts and integer equation solving, read-over-write and extensionality instances, datatype unfoldings, product tangents, equalities between shared terms, and quantifier instances. Bit-vectors and floats are circuits. Strings are encoded under length assumptions; a refutation counts only if it does not depend on them.

Two things guard the answers:

- **sat**: the model is evaluated against the formulas as written. The evaluator (`eval.cpp`, `fpeval.cpp`) uses big integers, exact rationals and a regex matcher, and none of the solver's encodings. If evaluation fails the answer is `unknown`.
- **unsat**: each learnt clause is a resolution chain and each lemma names its rule. The checker verifies chains, Farkas sums, rounded cuts, congruence, axiom schemas, quantifier instances and gates. Circuits and string encodings are validated by evaluation, exhaustively when small and by sampling otherwise; this is the one part of a proof that is tested rather than proved.

[docs/methods.md](docs/methods.md) describes the algorithms, [docs/proof-format.md](docs/proof-format.md) the proof format and exactly what is checked.

## Tests

```sh
python3 tests/examples_test.py        # every example and regression, with proofs
python3 tests/fuzz.py 0.1 1           # random formulas per theory against brute force (scale, seed)
python3 tests/proof_test.py 40        # random refutations through the checker
python3 tests/fp_test.py 0.1          # floating point against exact rounding and machine doubles
python3 tests/meta_test.py 0.2        # push/pop, metamorphic, cores, operator tables, regex, parser
python3 tests/horn_test.py            # Horn clauses against exact reachability
python3 tests/planted_bugs.py         # plants bugs and expects the tests to notice
cd web && npm ci && npm test          # TypeScript core, cross-checks, every view at 375 and 1024 px
```

Set `ENTAILER` to the binary if it is not `build/entailer`.

## Measured results

On an Intel Mac Pro under load (Apple clang 17, `-O2`). No wrong verdict occurred in the final build.

| Theory | Problems | sat | unsat | unknown | Oracle |
|---|---|---|---|---|---|
| Boolean | 10,000 | 5,536 | 4,464 | 0 | truth tables |
| EUF | 10,000 | 6,266 | 3,734 | 0 | congruent partitions |
| linear reals | 10,000 | 7,927 | 2,073 | 0 | exact Fourier-Motzkin |
| bounded integers with div, mod, ite | 10,000 | 4,634 | 5,366 | 0 | enumeration |
| unbounded integers, two variables | 600 | 420 | 180 | 0 | box of 141 by 141 |
| functions over integers | 10,000 | 6,414 | 3,586 | 0 | enumeration |
| integer products | 5,000 | 2,093 | 2,907 | 0 | enumeration |
| bit-vectors, width 1 to 4 | 10,000 | 5,480 | 4,520 | 0 | enumeration |
| arrays over bit-vectors | 10,000 | 7,475 | 2,525 | 0 | enumeration |
| arrays over uninterpreted sorts | 5,000 | 3,747 | 1,253 | 0 | finite models (sat side) |
| datatypes | 10,000 | 5,126 | 4,874 | 0 | values up to depth 3 (sat side) |
| all theories mixed | 3,000 | 2,401 | 599 | 0 | sampled models (sat side) |
| quantifiers | 3,000 | 2,010 | 980 | 10 | finite models up to size 2 (sat side) |
| strings up to length 3 | 3,000 | 1,620 | 1,380 | 0 | enumeration |
| strings, no bounds | 1,200 | 664 | 208 | 328 | enumeration (sat side) |

"sat side" means the oracle can only refute a wrong `unsat`; a wrong `sat` would have to pass the model evaluator.

- Floating point: 45,304 cases, every result forced by the solver, none unknown. Formats (3,3), half, single and double; the oracle is exact rational rounding, itself compared with the machine for doubles.
- Optimisation: 900 problems, 673 feasible, all optima equal to enumeration.
- Proofs: 785 random refutations over 13 theories and every refutation in the non-Horn examples accepted by the checker; 43 of 43 proofs with a shortened lemma rejected.
- Incremental: 1,057 checks in push/pop sessions equal to fresh runs; 1,932 metamorphic variants; 71 cores shown unsatisfiable and minimal; 5,157 operator table entries; 1,620 regex questions against Python `re`; 900 mutated inputs without a crash.
- AddressSanitizer and UndefinedBehaviorSanitizer: 4,120 random problems, 55 proofs, 3,527 floating-point cases and all examples without a report.
- Planted bugs: 12 of 12 noticed.
- The TypeScript core agrees with the C++ solver on 600 random problems.

Timing (`python3 scripts/bench.py`, 30 s limit, one process, wall time including start-up):

| Instance | Answer | Time |
|---|---|---|
| pigeonhole 7 / 8 | unsat | 0.20 s / 3.7 s |
| EUF diamond chain 11 | unsat | 0.22 s |
| EUF diamond chain 20 | unknown | limit |
| one machine, 7 jobs, one unit short | unsat | 0.84 s |
| array swap and back, 3 swaps | unsat | 0.16 s |
| bit-vector distributivity, 6 bits | unsat | 1.2 s |
| bit-vector distributivity, 8 bits | unknown | limit |
| commutativity of half-precision addition | unsat | 7.4 s |
| sudoku | sat | 0.22 s |

## Limitations

- It is slower than mature solvers by a wide margin on anything large. There is no preprocessing beyond local simplification, no bound propagation beyond single forms, and difference constraints go through the general simplex.
- Nonlinear arithmetic has no CAD and no Groebner basis. Irrational solutions, and many real problems that need them, are `unknown`.
- Integer problems without bounds can exhaust the branch-and-cut limit and answer `unknown`.
- Strings: variables up to 16 characters are searched. `str.from_int`, `str.replace_all`, regex replacement, and strings inside functions, arrays or datatypes are not supported. Word equations that need an inductive argument are `unknown`.
- Floating point: where the standard leaves a value open (`fp.min` of zeros with opposite signs, out-of-range conversions) the solver fixes one, so a problem that needs another choice is `unsat`.
- Floating point: `fp.rem` with more than 8 exponent bits, `fp.to_real` of a variable and `to_fp` of a non-constant real are `unknown`. Double-precision multiplication and division can be slow.
- Horn clauses: bounded unfolding, template invariants and k-induction only. With free constants, uninterpreted functions, selectors or division by a non-constant in a clause, a counterexample is reported as `unknown`. No PDR, no interpolation; proofs are not written for Horn or optimisation answers.
- Quantifier reasoning is incomplete; without a finite universe or a checkable model the answer is `unknown`.
- Recursive function definitions and parametric datatypes are rejected.
- Proof production turns the simplifier off, so it can be slower.
- The checker shares the reader, term table and evaluator with the solver; a reader bug would affect both.
- The TypeScript core covers Booleans, uninterpreted functions and linear arithmetic, for small problems.

## License

MIT, see [LICENSE](LICENSE).
