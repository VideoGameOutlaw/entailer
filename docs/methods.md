# Methods

## Pipeline

Text becomes hash-consed terms (`parser.cpp`, `parser_ops.cpp`, `term.cpp`). Without proofs, formulas pass through an
equivalence-preserving simplifier (`rewrite.cpp`). `smt.cpp` turns Boolean structure into clauses; every atom belongs
to a theory. `sat.cpp` searches. When every variable has a value, `finalCheck` asks each theory for a lemma; when none
has one, a model is built and evaluated.

## Search

Conflict-driven clause learning with two watched literals, activity-ordered decisions, saved phases, Luby restarts,
first-UIP learning with clause minimisation, and deletion of half of the learnt clauses by literal-block distance.
Theory propagations carry a token; the explanation is computed only if conflict analysis needs it. Learnt clauses
record their antecedents in trail order, so each is a checked resolution chain. Clauses may arrive at any point of the
search: the queue picks the watches and the backjump level.

Scopes use one selector literal per `push`; tracked assertions and assumptions use their own, and the final conflict
over them is the unsatisfiable core. Minimal cores drop assertions one at a time and re-solve.

## Equality

Congruence closure with a signature table, class merging by size, an undo trail, and a proof forest whose paths give
explanations. Equality atoms and predicates are propagated.

## Arithmetic

The tableau keeps slack variables for normalised linear forms with bounds in delta-rationals. Bounds on one form are
linked by two-literal clauses, which is all the bound propagation there is. A violated row with no usable column gives
a Farkas clause. Difference constraints use the same solver.

Integers: constants are rounded at the atom. At a feasible fractional point the solver alternates between
(a) solving the system of fixed integer forms over Z by unimodular elimination, producing a rational combination with
integer coefficients and a fractional constant when there is no solution, (b) a Chvatal-Gomory cut read off a tableau
row, and (c) a branching atom. Unbounded problems can exhaust the round limit and answer unknown.

Products become monomial variables. A wrong product value triggers zero, sign and tangent lemmas, each the product of
two bounds; every third round also guesses a value for one factor. The linear model is also tried as a model of the original formula. There is no cylindrical decomposition
and no Groebner basis; irrational solutions are never found.

## Theory combination

At a final check, terms equal in the congruence closure but different in their own theory get an equality atom, as do
arguments with equal values whose applications differ. The search decides the atom, preferring equal.

## Arrays and datatypes

Read-over-write instances are added for indices read from related arrays, extensionality for asserted disequalities.
Datatypes use constructor, selector and tester axioms on demand, splitting towards shallow constructors, plus a cycle
check through constructor arguments.

## Bit-vectors and floating point

Circuits are ripple-carry adders, shift-and-add multipliers and restoring dividers over hashed gates. Division by zero
needs no special case: restoring division yields all ones and the dividend.

Floats are unpacked to sign, unbiased exponent and normalised significand. Addition aligns with guard and sticky bits;
multiplication and fused multiply-add keep the exact product; division and square root produce extra quotient bits with
a sticky remainder; the remainder unrolls long division over the exponent range. One rounder serves all operators and
all five modes. NaN is canonical.

Choices where the standard leaves the value open: out-of-range `fp.to_ubv`/`fp.to_sbv` is all ones, `fp.to_real` of
NaN or infinity is 0, and `fp.min`/`fp.max` of zeros with opposite signs is the second argument.

## Strings

Each variable is encoded as a length (an unbounded integer) and K characters, under the assumption that its length is
at most K. The length facts of concatenation and the regular-language lemmas (length range, emptiness of intersections
of up to three memberships) hold without the assumption. If the refutation does not need the assumptions, the answer
is unsat; otherwise K grows through 1, 3, 6, 10, 16 and then the answer is unknown. Membership is a deterministic
automaton built from derivatives over character classes and unrolled along the characters.

## Quantifiers

Triggers are taken from the input or inferred and matched modulo the congruence closure, with a depth limit that rises
when nothing else applies. The candidate model then interprets every universal: finite domains (uninterpreted sorts as
the set of classes, small finite sorts in full) are enumerated, and for infinite sorts a second solver looks for a
counterexample in the model. Counterexamples become instances. Equality splits between elements keep universes small,
so finite models are found when they exist and are small.

## Optimisation

Objectives are minimised lexicographically by model improvement: exponential steps over the integers, and over the
reals a simplex minimisation under the bounds of the current Boolean assignment, which jumps to the local optimum and
detects unboundedness and unattained infima. Soft constraints become a weighted sum.

## Horn clauses

With `(set-logic HORN)`: bounded unfolding looks for a counterexample; Houdini weakens a template set (intervals,
octagon-like differences and sums, residues, small linear relations, Boolean arguments) to its greatest inductive
subset; k-induction with distinct states is tried for one linear predicate. There is no PDR and no interpolation.
