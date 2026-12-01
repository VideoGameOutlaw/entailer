# Proof format

`entailer --proof FILE problem.smt2` writes one block per `unsat` answer. `entailer-check problem.smt2 FILE` replays the
script, rebuilds the assertions in force at each check, and validates the block.

A block is a list of lines. Literals are `v+1` or `-(v+1)` for variable `v`; variable 0 is the constant true.

| Line | Meaning |
|---|---|
| `p entailer 1 K` | header; `K` counts `check-sat` and `check-sat-assuming` commands from 1 |
| `s NAME SORT` | declares a witness constant; the name starts with `@` and may not occur in the input, nor in a formula of an earlier `skolem` step when it gets its own |
| `d N TERM` | names a term; `?M` refers to an earlier `d M` |
| `a V N` | variable `V` stands for Boolean term `N`; each variable is defined once |
| `g V KIND L...` | variable `V` is a gate (`and`, `xor`, `ite`, `maj`) over literals of smaller variables |
| `b N L...` | the bits of term `N` (least significant first), or its truth value, are these literals |
| `c I RULE L... 0 ARGS` | clause `I` |
| `q I` | clause `I` is empty: the refutation is complete |

## Rules

| Rule | Arguments | How it is checked |
|---|---|---|
| `input` | `?f` | `f` is an assertion or assumption of this check, compared up to renaming of bound variables |
| `cnf` | `?t` | falsifying the clause contradicts one level of evaluation of the connective `t` |
| `gate` | | the same for a gate |
| `rup` | clause ids | unit propagation along exactly these clauses reaches a conflict (this is a resolution chain) |
| `la` | Farkas multipliers | the negated literals, scaled to coprime coefficients and rounded over the integers, add up to `0 < 0` or `c <= 0` with `c > 0` |
| `cg` | multipliers | as `la`, but the sum of all literals except the last is rounded before the last is used (a Chvatal-Gomory cut) |
| `trich` | `?e` | `e` is `x = y`, and the clause is `x = y or not x <= y or not y <= x` |
| `euf` | | congruence closure of the negated literals is inconsistent |
| `ite row1 row2 const-array array-ext dt-* div inst skolem nl-zero nl-fix` | `?f` and parameters | the checker builds the axiom from the parameters and compares it with `f` |
| `nl-prod` | `?f` | the conclusion is the product of the two hypotheses, compared as polynomials |
| `dt-cycle` | constructor terms | after congruence closure the constructor graph has a cycle |
| `blast` | `?e` | links the atom for `e` with the circuit output in its `b` line |
| `sampled fp-leaf bv2nat nat2bv` | `?f` | `f` is evaluated under 120 random interpretations; see below |

## What is proved and what is tested

Resolution, arithmetic, congruence, arrays, datatypes, quantifier instances and product lemmas are checked
deductively. Two parts are not:

* **Circuits.** Every gate is checked, but the claim that a network of gates computes, say, a 32-bit product or a
  rounded float is checked by running the network against the reference evaluator. All inputs are tried when there
  are at most 4096 of them; otherwise 160 vectors are sampled (48 above 8000 gates, 12 above 60000), with corner patterns favored.
* **Evaluated lemmas** (string encodings, regular-language facts, integer/bit-vector conversions) are evaluated the same way.

A bug in a wide circuit that only shows on rare inputs could therefore escape the checker. The evaluator is
independent of the circuits: bit-vectors use big integers and floats use exact rationals.

The checker shares the reader, the term table, the sort checker and the evaluator with the solver. It shares no
decision procedure, no simplifier and no clause database.
