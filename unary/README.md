# Unary Hackengarden outcome reduction

The paper is included as PDF and LaTeX. The complete Lean project is in the lean directory. Enter that directory and run `lake build` with Lean 4.19.0. For the reduction from ordinary quantified 3-CNF to explicit unary gardens, start with `UnaryGarden.Source.sparse_reduction` in `lean/UnarySparse.lean`. For the general strategy correspondence, read `UnaryGarden.Compiler.outcome_equivalence` in `lean/UnaryEquivalence.lean`. The proof guide in `lean/README.md` explains the cost model, the scope of the complexity conclusion, and the two concrete examples.

The mathematical proof appears in Unary-Hackengarden-outcomes.tex. The program uses Python 3 and the standard library. Each positive literal is a positive 1-based variable index, and a negative index denotes its negation. The quantifier string uses E for existential and A for universal.

Generate a garden for the statement that two variables have different truth values, with the universal variable first. Output lists stem heights by color. Each height means that many green edges topped by one edge of the specified color. All stems in the generated garden carry blossoms.

    python3 unary_garden.py AE '[[1,2],[-1,-2]]'

Run both Python checkers.

    python3 check_reduction.py
    python3 check_physical.py

Reproduce the two 24-flower examples by unrestricted numerical minimax on the final gardens. This optional solver requires a C++20 compiler and approximately 130 MiB of memory. Threshold zero means that the corresponding starter wins with no bare heaps.

    c++ -std=c++20 -O3 check_final_garden.cpp -o garden_check
    python3 check_examples.py

The expected pairs of thresholds, in Left-first and Right-first order, are (512,0) for EA and (0,0) for AE. Python's general minimax solver is for small checks. The polynomial-time algorithm asserted in the paper constructs the garden.
