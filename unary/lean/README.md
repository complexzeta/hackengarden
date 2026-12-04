# Unary Hackengarden in Lean

For a quantified Boolean formula with at most three literals per clause, the program writes a red and a blue list of stems. Every green edge occupies a separate token. Right wins when starting on every output. Left wins when starting exactly when the formula is true.

## Reproduce the proof

With Lean's toolchain manager installed, enter this directory and run

    lake build

The pinned compiler is Lean 4.19.0. This target uses only the standard library in the pinned distribution. It imports all modules in this directory, treats warnings as errors, and prints the axiom dependencies of its public theorems. To repeat just that audit, run

    lake env lean UnaryVerification.lean

## Where to start reading

1. **UnarySparse.lean, `UnaryGarden.Source.sparse_reduction`.** The source formula is an ordered list of quantifiers and a list of clauses, each a list of signed variable indices. In this sparse input, indices start at zero, the quantifiers are outermost first, and a true flag means existential. The dense compiler uses the opposite Boolean flag convention. The source bridge performs the conversion. The theorem covers every nonempty prefix and every matrix of width at most three. It states the outcomes of the explicit drawing and bounds the compiler's operation count by a fixed polynomial in the sparse input bit length. The same file connects arbitrary Boolean matrices to this source using Tseitin clauses.
2. **UnaryEquivalence.lean, `UnaryGarden.Compiler.outcome_equivalence`.** This is the strategic core. Its input has one optional sign for each variable in each clause. The proposition `Win` means that the player to move wins by the ordinary physical cutting rules. The function `flip` exchanges the players' colors.
3. **UnaryClasses.lean, `UnaryGarden.Classes.outcome_classes`.** This gives the exact N and R predicates on the output, and the L predicate after swapping colors. In the same file, `previous_polynomial` certifies a polynomial-time test for P on arbitrary unit-flower positions, including bare stems. `compose_reductions` takes a costed polynomial many-one reduction to quantified 3-CNF and composes it with the unary garden compiler.

## How the strategy proof works

For the forward direction, `Compiler.true_to_cards` follows a winning quantified strategy. For an existential variable, Left determines which sign is visible in the read interval. For a universal variable, both legal replies are covered. A clause card can be spent when the visible literal satisfies its clause.

For the reverse direction, fix one winning garden strategy. For each assignment of the universal variables, `Compiler.reply` determines Right’s replies and produces a complete history. `Compiler.successful_order` forces the three administrative and read stages for each variable in sequence. `Compiler.successful_evidence` proves that every clause spent in the resulting history has a true literal, even when Left uses the variable cards in an unusual order. Finally `Compiler.causal` compares two histories of the *same* strategy. Before the existential decision at variable i, both histories coincide whenever the earlier universal answers agree. This lets the decoded assignments assemble into one quantified winning strategy.

## The computational model

The compiler counts scalar operations, cell visits, and list allocations. Variable-length scans, table construction, the greedy separating family, both hands and unary emission are charged explicitly. `UnaryGarden.Cost.program_correct` identifies the costed program's output with the garden in the semantic proof. `Compiler.unary_size` bounds its unary size. `Cost.physical_words` and `Cost.leafWidth_bound` bound the bit length of every scalar subexpression in an emitted card. In the greedy row computation each individual weight is at most 16, since a request specifies at most four bits. The total weight is at most 16 times the number of remaining requests.

For the upper bound, `UnaryGarden.Space.search_correct` proves correctness of the executable exhaustive search. The search uses the edge count as its recursion fuel. `Space.full_stack` bounds space for active positions and their child lists by the cube of one plus the input's unary size. The proof also allows a child list to contain the same position more than once.

The complexity corollary uses the standard PSPACE-completeness of prenex quantified 3-CNF and the usual polynomial simulation of bounded-word algorithms on Turing machines. These are external complexity results. The project explicitly checks the game reduction, reduction composition, output size and algorithmic resource bounds. Readers using a Turing-machine or descriptive-complexity library must supply that library’s source-hardness theorem and the computational-model connection.

The polynomial bounds have large constants and degrees. For example, the normalized formula ∃x x with one clause produces twelve flowers and a tallest stem of 833,562,247,830,750,363,646 green edges. Use `Compiler.garden` to inspect the lists of numerical stem bounds. Building proofs with `lake build` never materializes those unary lists. Evaluating `Cost.program` explicitly would allocate one token per edge.

The Lean compiler generates a fixed number of separating rows and can retain redundant rows. The Python reference generator stops once all requests are covered. Each implements the construction in the paper. The two examples below use the physical positions produced by the Python generator.

## The two concrete examples

The matrix is (u ∨ v) ∧ (¬u ∨ ¬v). In each example, the definition named `position` gives the two lists of physical cut bounds. A bound of p represents p+1 green edges with a colored top edge. The heap list is empty. `NormalGarden.Win position` means Left wins when starting. `NormalGarden.Win (GardenQBF.flip position)` means Right wins when starting.

| File | Theorem | Meaning |
| --- | --- | --- |
| ExampleAE.lean | UnaryGarden.Examples.AE.outcome | Under ∀u ∃v, either starter wins. |
| ExampleEA.lean | UnaryGarden.Examples.EA.outcome | Under ∃u ∀v, Right wins as either starter. |

The proofs certify concrete attacking or defending strategies on the suited hands. The general simulation theorem transfers the result to the full physical move relation. A defense certificate may remove whole suits by a proved monotonicity lemma. The proof checker verifies the transitions, both lists of physical stem bounds, and both starting players. The C++ threshold of 512 is a separate computation, described in the paper.

## General statements

The names below are relative to the namespace `UnaryGarden`.

| File | Theorem | Statement |
| --- | --- | --- |
| UnaryClock.lean | Clock.clock_rigidity | A permutation reaching the final odd stage must spend every gate at its prescribed source. Each intervening guard fixes its stage. |
| UnaryFinish.lean | Finish.positive_trace | Under the high-field and permutation hypotheses, positive final score forces the terminal test to be last and the prefix to obey the clock. |
| UnaryCover.lean | Cover.family_correct | For N requests prescribing at most four bits each, a deterministic construction gives 16(floor(log₂ N)+1) rows, with Lean's convention log₂ 0 = 0. |
| UnaryWords.lean | Words.membership, Words.polynomial_word_bound | A literal word is contained in a clause mask exactly for membership. Its numerical value has an explicit polynomial bound in the numbers of variables and clauses. |
| UnaryGuards.lean | Guards.fits_variable, Guards.fits_clause, Guards.clause_membership | The high masks identify permitted variable and clause stages. A clause fixes a literal's reference exactly when the literal occurs in the clause. |
| UnaryVariable.lean | Variable.universal_updates, Variable.both_signs_fail, Variable.marker_fails | Both universal move orders give the prescribed exit. Both signs or a marker at a read exclude all clauses. This module also checks existential updates and transfers between variables. |
| UnaryProtocol.lean | Protocol.ordered_equivalence | Quantified truth is equivalent to winning the ordered game where Left can spend or defer witnessed clauses, including universal reads that witness nothing. |
| UnarySuits.lean | Tags.suit_equivalence, Tags.code_bound | Compact tags enforce following suit under unrestricted replies. Their values are quadratic in the label base. |
| UnaryOutcome.lean | Physical.height_bound, Physical.isP_correct | Physical stem heights have an explicit bound. On arbitrary unit-flower gardens, both starters lose exactly when the executable cancellation-and-Nim test returns true. |
| UnaryCertificates.lean | Cert.promised_outcomes | Nonempty suited hands with equal suit counts and regressive matched rounds give a garden where Left's starting result equals the suited result and Right always wins when starting. |
| UnarySpace.lean | Space.quadratic_stack | Every legal move reduces the edge count. The combined unary size of the positions on a depth-first branch is at most the square of the root's unary size. |
| UnaryEval.lean | Eval.update_correct, Eval.need_correct | The bitwise evaluator and inverse round threshold agree with the extremal definitions over all legal remnants. |

